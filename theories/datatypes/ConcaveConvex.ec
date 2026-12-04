require import AllCore RealSeries Distr Xreal Expectation List.  
require import StdOrder.
require Subtype Bigop.

(* -------------------------------------------------------------------- *)
(* Concavity                                                            *)

op concave (f:xreal -> xreal) = 
  forall t, 0%r <= t <= 1%r =>
  forall x y, 
    t%xr * f x + (1.0 - t)%xr * f y <= f (t%xr * x + (1.0 - t)%xr * y).
   
lemma concave_cst (c:xreal) : concave (fun x => c).
proof. rewrite /concave /=; case: c => //= /#. qed.

lemma concave_id : concave (fun x => x).
proof. by rewrite /concave. qed.

lemma concaveD f1 f2 : 
  concave f1 => concave f2 => concave (fun x => f1 x + f2 x).
proof.
  rewrite /concave => h1 h2 t ht x y.
  apply: (xle_trans ((t%xr * f1 x + (1%r - t)%xr * f1 y)
                         + (t%xr * f2 x + (1%r - t)%xr * f2 y))).
  + rewrite !mulmDr; [ by smt()| by smt() |].
  rewrite -!addmA xler_addl (addmC (_ * f1 y) (Rpbar.(+) _ _)).
    by rewrite -!addmA xler_addl addmC.
  by apply xler_add;[ apply h1 | apply h2].
qed.

lemma concaveMr f c : 
  0%xr <= c => concave f => concave (fun x => f x * c).
proof.
  rewrite /concave => hc h t ht x y.
  rewrite !mulmA.
  apply (xle_trans ((t%xr * f x + (1%r - t)%xr * f y) * c)); first by apply xmulmDl_le.
  apply/xler_mulr/h/ht/hc.
qed.

lemma concaveMl f c : 
  0%xr <= c => concave f => concave (fun x => c * f x).
proof.
  rewrite /concave => hc h t ht x y.
  by rewrite !(mulmC c); apply (concaveMr f c hc h).
qed.

hint solve 0 concave : concave_cst concave_id concaveD concaveMr concaveMl.

(* -------------------------------------------------------------------- *)
(* Increasing                                                           *)

op increasing (f:xreal -> xreal) = 
  forall (x y: xreal), x <= y => f x <= f y.

lemma increasing_cst (c:xreal) : increasing (fun x => c).
proof. rewrite /increasing /=; case: c => //= /#. qed.

lemma increasing_id : increasing (fun x => x).
proof. by rewrite /increasing. qed.

lemma increasingD f1 f2 : 
  increasing f1 => increasing f2 => increasing (f1 + f2).
proof.
  rewrite /increasing => h1 h2; smt(xle_trans xler_add).
qed.

lemma increasingCr f c :
  increasing f => 0%xr <= c => increasing (fun x => f x * c).
proof.
  rewrite /increasing => hf hc x y hxy.
  apply xler_mulr; [ by apply hc | by apply/hf/hxy].
qed.

lemma increasingCl f c :
  increasing f => 0%xr <= c => increasing (fun x => c * f x).
proof.
  rewrite /increasing => hf hc x y hxy.
  apply xler_mull; [ by apply hc | by apply/hf/hxy].
qed.

lemma increasingM f1 f2 :
  (forall x, 0%xr <= f1 x) => (forall x, 0%xr <= f2 x) =>
  increasing f1 => increasing f2 => increasing (f1 * f2).
proof.
  rewrite /increasing => hf1 hf2 h1 h2.
  move => x y xy_le; apply xler_mul; [apply hf1 | apply hf2 | apply/h1/xy_le|apply/h2/xy_le].
qed.

hint solve 0 increasing : increasing_cst increasing_id increasingD increasingM.

(* -------------------------------------------------------------------- *)
(* Concave + Increasing                                                 *)

op concave_incr (f:xreal -> xreal) = 
  concave f /\ increasing f.

lemma concave_incr_cst (c:xreal) : concave_incr (fun x => c).
proof. split; [apply concave_cst | apply increasing_cst]. qed.

lemma concave_incr_id : concave_incr (fun x => x).
proof. split; [apply concave_id | apply increasing_id]. qed.

lemma concave_incrD f1 f2 : 
  concave_incr f1 => concave_incr f2 => concave_incr (fun x => f1 x + f2 x).
proof.
  by move=> [h1c h1i] [h2c h2i]; split; [apply concaveD | apply increasingD].
qed.

lemma concave_incrMr f c : 
  0%xr <= c => concave_incr f => concave_incr (fun x => f x * c).
proof.
  move=> hc0 [hc hi]; split; [by apply concaveMr | by apply increasingCr].
qed.

lemma concave_incrMl f c : 
  0%xr <= c => concave_incr f => concave_incr (fun x => c * f x).
proof.
  move=> hc0 [hc hi]; split; [by apply concaveMl | by apply increasingCl].
qed.

hint solve 0 concave_incr : 
  concave_incr_cst concave_incr_id.

hint solve 1 concave_incr :
  concave_incrD concave_incrMr concave_incrMl.

lemma concave_incr_cxr (b:bool) (f : xreal -> xreal) : 
  concave_incr f => concave_incr (fun x => b `|` f x).
proof.
  case b; first by trivial.
  move => hb hc.
  have ->: (fun (x : xreal) => false `|` f x) = (fun (x : xreal) => oo) by trivial.
  smt().
qed.

lemma concave_incr_if (b:bool) (f1 f2: xreal -> xreal) : 
  concave_incr f1 => concave_incr f2 => concave_incr (fun x => if b then f1 x else f2 x).
proof. by case b. qed.

hint solve 2 concave_incr : concave_incr_cxr concave_incr_if.

(* -------------------------------------------------------------------- *)

op convex (f : xreal -> xreal) : bool =
  forall t, 0%r <= t <= 1%r =>
  forall x y, 
    f (t%xr * x + (1%r - t)%xr * y) <= t%xr * f x + (1%r - t)%xr * f y.

lemma convex_cst (c:xreal) : convex (fun x => c).
proof. rewrite /convex /=; case: c => //= /#. qed.

lemma convex_id : convex (fun x => x).
proof. by rewrite /convex. qed.

lemma convexD f1 f2 : 
  convex f1 => convex f2 => convex (fun x => f1 x + f2 x).
proof.
  rewrite /convex => h1 h2 t ht x y.
  apply: (xle_trans ((t%xr * f1 x + (1%r - t)%xr * f1 y)
                         + (t%xr * f2 x + (1%r - t)%xr * f2 y))).
    by apply xler_add;[ apply h1 | apply h2].
  rewrite !mulmDr; [smt() | smt() |].
  rewrite !addmA xler_addr -!addmA xler_addl (addmC (_ * f1 y)) //.
qed.

lemma convexMr f c : 
  0%xr <= c => is_real c =>
  convex f => convex (fun x => f x * c).
proof.
  move => hc hrc.
  rewrite /convex => h t ht x y.
  rewrite !mulmA -(to_real_is_real c) //.
  rewrite -mulmDl //; [ by smt() | by rewrite xler_mulr //; [by smt() | by apply h]].
qed.

lemma convexMl f c : 
  0%xr <= c => is_real c =>
  convex f => convex (fun x => c * f x).
proof.
  move => hc hrc.
  rewrite /convex => h t ht x y.
  rewrite !mulmA -(to_real_is_real c) //.
  rewrite (mulmC t%xr (to_real c)%xr) (mulmC (1%r - t)%xr (to_real c)%xr) -!mulmA.
  rewrite -mulmDr //; [ by smt() | by rewrite xler_mull //; [by smt() | by apply h]].
qed.

hint solve 0 convex : convex_cst convex_id convexD convexMr convexMl.

op cont_at_oo (f : xreal -> xreal) =
  (forall (r : real), f r%xr = 0%xr) => f oo = 0%xr.

op convex_incr (f:xreal -> xreal) = 
  convex f /\ increasing f /\ f 0%xr <= 0%xr /\ cont_at_oo f.

lemma convex_incr_zero : convex_incr (fun _ => 0%xr).
proof. by split; [by apply convex_cst | split; [by apply increasing_cst | by trivial]]. qed.

lemma convex_incr_id : convex_incr (fun x => x).
proof. by split; [by apply convex_id | split; [by apply increasing_id | by rewrite /= /cont_at_oo /#  ]]. qed.

lemma convex_incrD f1 f2 : 
  convex_incr f1 => convex_incr f2 => convex_incr (fun x => f1 x + f2 x).
proof.
  rewrite /convex_incr.
  move=> [c1 [i1 [z1 o1]]] [c2 [i2 [z2 o2]]].
  split; 1: by apply convexD.
  split; 1: by apply increasingD.
  split; 1: by apply (xle_trans (f1 0%xr + 0%xr)); [ by apply/xler_addl/z2 | by rewrite /= z1 ].
  move=> h /=.
  have e1 : forall (r1 r2 : real), r1 <= r2 => f1 r1%xr = f1 r2%xr.
    move => r1 r2 hr; apply xle_antisym.
      rewrite i1 /= //.
    apply (xler_add2r (to_real (f2 r1%xr))).
    rewrite to_real_is_real.
      have : f1 r1%xr + f2 r1%xr = 0%xr by apply h.
      case (f2 r1%xr); by case (f1 r1%xr); by trivial.
    apply (xle_trans (f1 r2%xr + f2 r2%xr)).
      by rewrite xler_addl i2 /= hr.
    by rewrite !h.
  have f10_ : f1 0%xr = 0%xr.
    apply xle_antisym; first by apply z1.
    by rewrite -(addm0 (f1 0%xr)) -{1} (h 0%r) xler_addl z2. 
  have f10 : forall (r : real), f1 r%xr = 0%xr.
    move => r; rewrite -f10_.
    by case (r <= 0%r) => hr; [ by apply/e1/hr | by apply/eq_sym/e1; smt()].
  rewrite o1; first by apply f10.
  by rewrite o2; first  by move => r; rewrite -(h r) f10.
qed.

lemma mulm_le0_ge0 (x y : xreal) : x <= 0%xr => 0%xr <= y => x * y <= 0%xr.
proof.
  case (x) => [r /= hr |  | _ ]; [ | by trivial | by smt() ].
  case (y) => [t /= ht | _ |  ]; [ | by smt() | by trivial ].
  by apply RealOrder.mulr_le0_ge0.
qed.

lemma convex_incrMr f c : 
  0%xr <= c => is_real c =>
  convex_incr f => convex_incr (fun x => f x * c).
proof.
  move=> hc0 hrc [hc [hi [hz h]]].
  split; first by apply convexMr.
  split; first by apply increasingCr; [by apply hi | by trivial].
  split; first by apply mulm_le0_ge0.
  move => hoo.
  case (c = 0%xr) => [| hc_0]; first by trivial.
  rewrite h //; move => r.
  have -> //: f r%xr = 0%xr \/ c = 0%xr => f r%xr = 0%xr by rewrite hc_0.
  by apply/mulf_eq0/hoo.
qed.

lemma convex_incrMl f c : 
  0%xr <= c => is_real c =>
  convex_incr f => convex_incr (fun x => c * f x).
proof.
  move=> hc0 hrc [hc [hi [hz h]]].
  have ->: (fun (x : xreal) => c * f x) = (fun (x : xreal) => f x * c).
    by apply fun_ext => x; apply mulmC.
  by apply convex_incrMr.
qed.

hint solve 0 convex_incr : 
  convex_incr_zero convex_incr_id.

hint solve 1 convex_incr :
  convex_incrD convex_incrMr convex_incrMl.

lemma convex_incr_cxr (b:bool) (f : xreal -> xreal) :
  convex_incr f => convex (fun x => b `|` f x) /\ increasing (fun x => b `|` f x).
proof.
  move => [hc [hi [h0 hoo]]]; case b; first by trivial.
  move => _.
  have ->: (fun (x : xreal) => false `|` f x) = (fun (x : xreal) => oo) by trivial.
  split; last by trivial.
  move => t ht x y.
  case (t = 0%r) => ht0; rewrite ht0 /= //.
  have ->: 0%r < t by smt().
  case (1%r - t = 0%r) => ht1 //.
  by rewrite (: 0%r < 1%r - t ) /#.
qed.

lemma convex_incr_if (b:bool) (f1 f2: xreal -> xreal) : 
  convex_incr f1 => convex_incr f2 => convex_incr (fun x => if b then f1 x else f2 x).
proof. by case b. qed.

hint solve 2 convex_incr : convex_incr_cxr convex_incr_if.

(* -------------------------------------------------------------------- *)
lemma trans_help P Q f : (P => Q) => (P `|` f) = oo \/ Q.
proof. case P => />. qed.

