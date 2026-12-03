require import AllCore RealSeries Distr StdBigop Set List Xreal.
require import StdOrder DBool DInterval.
require Subtype Bigop.
import Bigreal Bigint RealOrder Lift Biased.

lemma Ep_pos (d : 'a distr) f : Ep d f = Ep d (to_pos f).
proof.
  rewrite /Ep xsum_pos. apply xsum_eq => a /=.
  rewrite /to_pos.
  case (mass d a = 0%r) => hm0; first by smt().
  case (f a < 0%xr) => hf.
  by have -> //: (mass d a)%xr * f a < 0%xr by smt(ge0_mass).
  by have -> //: ! (mass d a)%xr * f a < 0%xr by smt(ge0_mass).
qed.

lemma eq_Ep ['a] (d : 'a distr) (f g : 'a -> xreal) :
  (forall (x : 'a), x \in d => f x = g x) => 
  Ep d f = Ep d g.
proof.
  rewrite /Ep /= => hfg; apply xsum_eq => x /=.
  case (x \in d) => hx; first by rewrite hfg //.
  rewrite massE; have -> //: mu1 d x = 0%r by apply supportPn.
qed.

lemma to_pos_le_to_pos x y : x <= y => x%pos <= y%pos.
proof.
  move => hxy.
  case (x < 0%xr) => hx; first by rewrite {1} /Rpbar.to_pos hx /= ge0_pos.
  have hy : ! y < 0%xr by smt().
  by rewrite /to_pos hx hy /= hxy.
qed.

lemma le_Ep ['a] (d: 'a distr) (f g : 'a -> xreal) : 
   (forall (x : 'a), x \in d => f x <= g x) => 
  Ep d f <= Ep d g.
proof.
  rewrite Ep_pos (@Ep_pos _ g) /Ep /= => h.
  apply xsum_le => x //=.
  case (x \in d) => hx.
    apply xler_mull; first by rewrite /= ge0_mass.
    apply/to_pos_le_to_pos/h/hx.
  rewrite massE; have -> //: mu1 d x = 0%r by apply supportPn.
qed.

lemma xmuE (d : 'a distr) E : (mu d E)%xr = xsum (fun (x : 'a) => if E x then (mu1 d x)%xr else 0%xr).
proof.
  have hfpos: to_real (to_pos (fun (x0 : 'a) => if E x0 then (mu1 d x0)%xr else 0%xr))
            = fun (x0 : 'a) => if E x0 then mu1 d x0 else 0%r.
    rewrite fun_ext => a /=.
    case (E a) => hE; by rewrite to_pos_pos /= ?ge0_mu1 //.            
  rewrite muE xsum_fin_sum.
    rewrite xsum_neq_oo.
    split; first by rewrite is_real_pos /is_real => a /=; by case (E a).
    rewrite hfpos.
    apply summable_mu1_cond.
  simplify; apply eq_sum; by rewrite hfpos.
qed.

lemma EpC ['a] (d : 'a distr) (c : xreal):
   Ep d (fun (_ : 'a) => c) = (weight d)%xr * to_pos c.
proof.
  rewrite /Ep; case: c => [c | | ].
  + case (c < 0%r) => hc; first by rewrite /to_pos /= hc /= xsum_0 => x /=; smt(ge0_mass).
    rewrite (@xsum_eq (fun (x : 'a) => (mass d x)%xr * c%xr)) // -xsum_mulr; first by smt().
    rewrite to_pos_pos; first by smt().
    rewrite xmuE; congr.
    apply xsum_eq => x /=; by rewrite massE.
  + case (exists a, a \in d) => [[a ha] | /negb_exists //= ha].
      rewrite (xsum_oo _) /=; first by exists a; rewrite massE; smt().
      by smt(weight_eq0 ge0_weight).
    have mu1_0: forall a, mu1 d a = 0%r by smt(ge0_mu1).
    have -> //= : weight d = 0%r by rewrite weightE sum0_eq //.
    apply xsum_0; by move => a //=; rewrite massE mu1_0.
  + case (exists a, a \in d) => [[a ha] | /negb_exists //= ha].
      rewrite /to_pos /= xsum_0 => x /=.
      by rewrite massE; smt(ge0_mu).
    have mu1_0: forall a, mu1 d a = 0%r by smt(ge0_mu1).
    have -> //= : weight d = 0%r by rewrite weightE sum0_eq //.
    apply xsum_0; by move => a //=; rewrite massE mu1_0.
qed.
    
lemma EpsZ ['a] (d: 'a distr) (c:real) (f: 'a -> xreal) :
  0%r <= c => Ep d (fun x => c%xr * f x) = c%xr * Ep d f.
proof.
  move => hc.
  rewrite /Ep xsum_mull; first by exact hc.
  apply xsum_eq => a //=; rewrite /( ** ).
  case (mu1 d a = 0%r) => hm; first by smt().
  case (c = 0%r) => hc'; first by smt().
  rewrite -!xmulzA; by smt().
qed.

lemma EpD ['a] (d : 'a distr) (f1 f2 : 'a -> xreal) : 
  Ep d (to_pos f1 + to_pos f2) = Ep d f1 + Ep d f2.
proof.
  rewrite /Ep -xsumD.
  apply xsum_eq => a /=.
  case (mass d a = 0%r) => hm; first by rewrite hm.
  rewrite /to_pos; by smt(ge0_mass).
qed.

lemma Ep_mu (d:'a distr) (p:'a -> bool): 
  Ep d (fun a => (p a)%xr) = (mu d p)%xr.
proof.
  rewrite /Ep xmuE.
  apply xsum_eq => x /=; rewrite massE.
  by case (p x) => hp.
qed.

lemma Ep_mu1 d f: Ep d f = xsum (fun (x : 'a) => (mu1 d x)%xr * f x).
proof.
  by rewrite /Ep; apply xsum_eq => x /=; rewrite massE.
qed.

lemma Ep_fin ['a] J (d : 'a distr) f : 
  uniq J => 
  (forall (x : 'a), mu1 d x <> 0%r => x \in J) =>
  Ep d f = BXA.big predT (fun x => (mu1 d x)%xr * (f x)%pos) J.
proof.
  move=> uJ hJ; rewrite Ep_pos /Ep /=.
  rewrite (@xsum_fin J) // /=.
  + move => x /=; rewrite massE.
    case (mu1 d x = 0%r) => hmu0; first by rewrite hmu0 /=.
    by move => _; apply hJ.
  + move => x _.
    rewrite pxmul_ge0 /=; [ by apply ge0_mass | by apply ge0_pos].
  apply BXA.eq_big; [by trivial | by move => i /=; rewrite massE].
qed.

(* -------------------------------------------------------------------- *)
lemma Ep_dnull ['a] f : Ep dnull<:'a> f = 0%xr.
proof. by rewrite (@Ep_fin []) // => x; rewrite dnull1E. qed.

(* -------------------------------------------------------------------- *)
lemma Ep_dunit ['a] (x : 'a) f : Ep (dunit x) f = (f x)%pos.
proof. 
  rewrite (@Ep_fin [x]) //; 1: by move=> x'; rewrite dunit1E /#.
  by rewrite BXA.big_seq1 /( ** ) /= dunit1E.
qed.

(* -------------------------------------------------------------------- *)
lemma Ep_dlet (d : 'a distr) (F : 'a -> 'b distr) f : 
  Ep (dlet d F) f = Ep d (fun x => Ep (F x) f).
proof.
  rewrite Ep_mu1 //= xsum_pos.
  rewrite (@xsum_eq (fun (y : 'b) => xsum (fun (x : 'a) => (mu1 d x * mu1 (F x) y)%xr * f y))).
  + move => b //=; rewrite dlet1E.
    pose w a := (mu1 d a * mu1 (F a) b).
    have sum_mus : summable w.
      by rewrite /w //=; apply summable_mu1_wght.
    have ->: sum w = sum (to_real (to_pos (fun x => (w x)%xr))).
      apply eq_sum => x /=.
      rewrite to_pos_pos /= /w //; first by apply mulr_ge0; apply ge0_mu1.
    rewrite -xsum_fin_sum.
      apply xsum_neq_oo; split; first by apply is_real_pos.
      apply summable_real_pos; rewrite /to_real /= sum_mus.
    case (0%xr <= f b) => hfb.
      rewrite -xsum_scale_mdr; first by apply hfb.
      rewrite to_pos_pos; first by apply xsum_ge0.
      apply xsum_eq => x /=.
      congr; congr; trivial.
    have ->: xsum (fun (x : 'a) => (mu1 d x * mu1 (F x) b)%xr * f b) = 0%xr.
      apply xsum_0 => x /=.
      move : hfb.
      case (f b) => [fb | |]; by smt(ge0_mu).
    rewrite /to_pos.
    case (xsum (fun (x : 'a) => (w x)%xr) = 0%xr); first by move => hx0; rewrite hx0.
    have : 0%xr <= xsum (fun (x : 'a) => (w x)%xr) by smt(xsum_ge0).
    case (xsum (fun (x : 'a) => (w x)%xr)) => [x | |]; by smt().
  rewrite xsum_exchange //= Ep_mu1.
  apply xsum_eq => a //=.
  rewrite Ep_mu1 -xsum_scale_mdl; first by smt(ge0_mu1).
  apply xsum_eq => x /=.
  by rewrite mulmA.
qed.

(* -------------------------------------------------------------------- *)
lemma Ep_dmap (d:'a distr) (F: 'a -> 'b) (f: 'b -> xreal) : 
  Ep (dmap d F) f = Ep d (fun x => f (F x)).
proof.
  rewrite (@Ep_pos d) /dmap Ep_dlet; apply eq_Ep => x _ /=; apply Ep_dunit.
qed.

(* -------------------------------------------------------------------- *)
lemma Ep_duniform ['a] (s : 'a list) (f : 'a -> xreal) :
  Ep (duniform s) f =
    (1%r / (size ((undup s)))%r)%xr * BXA.big predT (to_pos f) (undup s).
proof.
  case (s = []) => hs; first rewrite hs /=.
    have ->: duniform [] = dnull<:'a>.
    rewrite /duniform /= /MRat.drat /MRat.mrat; smt().
    rewrite Ep_dnull //.
  rewrite (@Ep_fin (undup s)) 1:undup_uniq.
  + move=> x hx; rewrite mem_undup -supp_duniform; smt(ge0_mu).
  rewrite mulr_sumr //.
    have -> /=: 1%r / (size (undup s))%r = inv (size (undup s))%r by trivial.
    apply invr_ge0; smt(size_ge0).
  apply BXA.eq_big_seq => /= x; rewrite mem_undup => hx.
  by rewrite duniform1E hx.
qed.

(* -------------------------------------------------------------------- *)

lemma Ep_dbool (f : bool -> xreal) :
  Ep {0,1} f = (0.5)%xr * to_pos (f true) + (0.5)%xr * to_pos (f false).
proof.
  rewrite (Ep_fin [true; false]) 1://; 1: smt(supp_dbool).
  by rewrite BXA.big_consT BXA.big_seq1 /= !dbool1E.
qed.

lemma Ep_dbiased (p : real) (f : bool -> xreal) :
  0%r <= p <= 1%r => Ep (dbiased p) f = p%xr * to_pos (f true) + (1%r - p)%xr * to_pos (f false).
proof.
  move=> ?; rewrite (Ep_fin [true; false]) //; 1: by case.
  by rewrite /BXA.big /predT /= !dbiased1E /= !clamp_id //.
qed.

(* -------------------------------------------------------------------- *)
lemma Ep_dinterval (f : int -> xreal) i j:
  Ep [i..j] f = 
    (if i <= j then 1%r / (j - i + 1)%r else 0%r)%xr * 
       BXA.big predT (to_pos f) (range i (j + 1)).
proof.
  rewrite (Ep_fin (range i (j + 1))) 1:range_uniq. 
  + by move=> x; have := supp_dinter i j x; rewrite mem_range; smt(ge0_mu).
  rewrite mulr_sumr //; first by smt().
  apply BXA.eq_big_seq => x /mem_range hx /=.
  rewrite dinter1E /#.
qed.

lemma Ep_dinterval_le (f : int -> xreal) (i j : int) :
  i <= j => 
  Ep [i..j] f = (1%r / (j - i + 1)%r)%xr * BXA.big predT (to_pos f) (range i (j + 1)).
proof. by move=> h; rewrite Ep_dinterval h. qed.

(* -------------------------------------------------------------------- *)

lemma Ep_tail_sum_int (d : int distr):
    Ep d (%xr) =
    xsum (fun(i:int) => if 0 < i then (mu d (fun(x)=> i <= x))%xr else 0%xr).
proof.
  rewrite Ep_pos (@eq_Ep _ _ (fun (i : int) => if 0 <= i then i%xr else 0%xr)). 
    move => x hx /=; by case (0 <= x) => hc; [by rewrite to_pos_pos; smt() | by smt()].
  rewrite Ep_mu1 (@xsum_eq (fun (a : int) => xsum (fun (i) => (mu1 d a)%xr * if 0 <= a then
             (if 0 < i <= a then 1%xr else 0%xr) else 0%xr))).
    move => a /=.
    case (0 <= a) => ha.
      have ->: (mu1 d a * a%r)%xr = (mu1 d a)%xr * a%xr by trivial.
      have ->: a%xr = xsum (fun (i : int) => if 0 < i <= a then 1%xr else 0%xr).
        rewrite (@xsum_fin (range 1 (a+1))); first by apply range_uniq.
          move => x /=.
          case (0 < x <= a) => hx hd /=; by apply mem_range; by smt().
          move => x hx /=; smt().
        rewrite (@BXA.eq_big_int _ _ _ (fun _=>1%xr)).
          move => i hi /=; smt().
        rewrite bigi_const_mul; by smt().
      by rewrite xsum_scale_mdl.
    by smt(xsum_0).
  rewrite xsum_exchange /=.
  apply xsum_eq => i /=.
  case (0 < i) => hi /=; last by apply xsum_0 => a /= //.
  rewrite xmuE.
  apply xsum_eq => a /=.
  case (i <= a) => hia /=; last by trivial.
  have -> /= //: 0 <= a by smt().
qed.

lemma Ep_tail_sum: forall (d : 'a distr) (f : 'a -> int),
    Ep d ((%xr) \o f) =
    xsum (fun(i:int)=> if 0 < i then (mu d (fun x=> i <= (f x)))%xr else 0%xr).
proof.
  move => d f.
  rewrite (@eq_Ep _ _ (fun i => (fun (i : int) => i%xr) (f i))); first by trivial.
  rewrite -Ep_dmap Ep_tail_sum_int.
  apply xsum_eq => i /=.
  by case (0 < i) => hi; [by rewrite dmapE | by trivial].
qed.

(* -------------------------------------------------------------- *)

op (`|`) (b:bool) (x : xreal) = 
   if b then x else oo.

lemma cxr_true (x:xreal) : true `|` x = x
by [].
hint simplify cxr_true.

lemma cxrA (b1 b2 : bool) (f : xreal) : b1 `|` (b2 `|` f) = (b1 /\ b2) `|` f.
proof. rewrite /(`|`) /#. qed.
hint simplify cxrA.

lemma xle_cxr_r b (f1 f2 : xreal) : (b => f1 <= f2) => f1 <= (b `|` f2).
proof. by rewrite /(`|`); case:b. qed.

lemma xle_cxr_l b (f1 f2 : xreal) : b => f1 <= f2 => (b `|` f1) <= f2.
proof. move=> />. qed.

lemma xle_cxr b1 b2 (f1 f2 : xreal): 
  (b2 => (b1 /\ f1 <= f2)) => 
  (b1 `|` f1) <= (b2 `|` f2).
proof. move=> h; apply xle_cxr_r => /h />. qed.

lemma xle_cxr_b b1 b2 f : 
   (b1 => b2) =>
   b2 `|` f <= b1 `|` f.
proof. move=> h; apply xle_cxr_r => /h />. qed.

lemma xle_cxr_f b (f1 f2 : xreal) : 
   (b => f1 <= f2) =>
   b `|` f1 <= b `|` f2.
   proof. by move=> h;apply xle_cxr => />. qed.

lemma if_cxr (b b1 b2:bool) (f1 f2: xreal) : 
  (if b then (b1 `|` f1) else (b2 `|` f2)) = 
  (if b then b1 else b2) `|` if b then f1 else f2.
proof. smt(). qed.

lemma if_cxr_l (b b1:bool) (f1 f2: xreal) : 
  (if b then (b1 `|` f1) else f2) = 
  (b => b1) `|` if b then f1 else f2
by smt().

lemma if_cxr_r (b b2:bool) (f1 f2: xreal) : 
  (if b then f1 else (b2 `|` f2) ) = 
  (!b => b2) `|` if b then f1 else f2
by smt().

lemma cxrDl b (f1 f2:xreal) : Noo < f2 => b `|` f1 + f2 = b `|` (f1 + f2).
proof. by rewrite /(`|`); case: b; [by trivial | by smt()]. qed.

lemma cxrDr b (f1 f2:xreal) : Noo < f1 => f1 + (b `|` f2)  = b `|` (f1 + f2).
proof. by rewrite /(`|`); case: b; [by trivial | by smt()]. qed.
hint simplify cxrDl, cxrDr.
(* FIXME: be able to add this 
 if_cxr, if_cxr_l, if_cxr_r.
*)

lemma Ep_cxr (d:'a distr) (b:'a -> bool) (f:'a -> xreal) : 
  Ep d (fun x => b x `|` f x) = 
  (forall x, x \in d => b x) `|` Ep d f. 
proof.
  rewrite !Ep_mu1 /(`|`) /=.
  case: (forall (x : 'a), x \in d => b x) => [hall | /negb_forall [x //= /negb_imply [/supportP mux nbx]]].
  + apply xsum_eq; move => a //=.
    case (a \in d); first by move => ha; rewrite (@hall _ ha) //=.
    move => /supportPn -> //=.
  apply (@xsum_oo _ _) => //=.
  exists x.
  rewrite nbx /( **) //=.
  by smt(ge0_mu). 
qed.

op En (d : 'a distr) (f : 'a -> xreal) = Ep d ((-) f).

op E (d : 'a distr) (f : 'a -> xreal) =
  if (xsummable (fun x => (mu1 d x)%xr * (f x)%pos) \/ xsummable (fun x => (mu1 d x)%xr * (xopp (f x))%pos) ) then Ep d f - En d f else 0%xr.
  
