require import AllCore RealSeries Distr StdBigop Set List Xreal Xsum.
require import StdOrder DBool DInterval.
require Subtype Bigop.
import Bigreal Bigint RealOrder Lift Biased.

op Ep (d : 'a distr) (f : 'a -> xreal) : xreal =
  xsum (d ** f).

lemma Ep_pos (d : 'a distr) f : Ep d f = Ep d (to_pos f)
  by rewrite /Ep xsum_pos; apply xsum_eq => a; rewrite to_pos_mu //.

lemma eq_Ep ['a] (d : 'a distr) (f g : 'a -> xreal) :
  (forall (x : 'a), x \in d => f x = g x) => 
  Ep d f = Ep d g.
proof. by rewrite /Ep /= => /eq_md ->. qed.

lemma le_Ep ['a] (d: 'a distr) (f g : 'a -> xreal) : 
   (forall (x : 'a), x \in d => f x <= g x) => 
  Ep d f <= Ep d g.
proof.
  rewrite Ep_pos (Ep_pos _ g) /Ep /= => h.
  apply xsum_le => a //=.
  rewrite -(to_real_is_real (mu1 d a)) // xler_md; first by smt(ge0_mu).
  move => hr.
  case (f a < 0%xr) => hfa_; first by rewrite /(to_pos (f a)) hfa_ /= ge0_pos.
  have ha : a \in d by smt().
  have hfa : 0%xr <= f a by smt().
  by rewrite !to_pos_pos; [ by apply hfa | by apply (xle_trans (f a)); [apply hfa | apply/h/ha] | by apply/h/ha].
qed.

lemma EpC ['a] (d : 'a distr) (c : xreal):
   Ep d (fun (_ : 'a) => c) = weight d * to_pos c.
proof.
  rewrite /Ep; case: c => [c | | ].
  + case (c < 0%r) => hc; first by rewrite /to_pos /= hc /= xsum_0 => x /=; smt(ge0_mu).
    rewrite -xsum_mulr; first by smt().
    rewrite to_pos_pos; first by smt().
    rewrite muE; congr.
    by apply xsum_eq => x.
  + case (exists a, 0%xr < mu1 d a) => [[a ha] | /negb_exists //= ha].
      rewrite (xsum_oo _) /=; first by exists a; smt().
      by smt(weight_eq0 ge0_weight).
    have mu1_0: forall a, mu1 d a = 0%xr by smt(ge0_mu1).
    have -> //= : weight d = 0%xr by rewrite weightE xsum_0 /= => x; rewrite mu1_0.
    apply xsum_0; by move => a //=; rewrite mu1_0.
  + case (exists a, 0%xr < mu1 d a) => [[a ha] | /negb_exists //= ha].
      rewrite /to_pos /= xsum_0 => x /=.
      by smt(ge0_mu).
    have mu1_0: forall a, mu1 d a = 0%xr by smt(ge0_mu1).
    have -> //= : weight d = 0%xr by rewrite weightE xsum_0 /= => x; rewrite mu1_0.
    apply xsum_0; by move => a //=; rewrite mu1_0.
qed.
    
lemma EpsZ ['a] (d: 'a distr) (c:real) (f: 'a -> xreal) :
  0%r <= c => Ep d (fun x => c%xr * f x) = c%xr * Ep d f.
proof.
  move => hc.
  rewrite /Ep xsum_mull; first by exact hc.
  apply xsum_eq => a //=; rewrite /( ** ).
  case (mu1 d a = 0%xr) => hm; first by smt().
  case (c = 0%r) => hc'; first by smt().
  rewrite -!xmulzA; by smt().
qed.

lemma EpD ['a] (d : 'a distr) (f1 f2 : 'a -> xreal) : 
  Ep d (to_pos f1 + to_pos f2) = Ep d f1 + Ep d f2.
proof.
  rewrite /Ep -xsumD.
  apply xsum_eq => a.
  rewrite !to_pos_mu /=.
  by rewrite -(to_real_is_real (mu1 d a)) // mulmDr; smt(ge0_mu).
qed.

lemma Ep_mu (d:'a distr) (p:'a -> bool): 
  Ep d (fun a => (p a)%xr) = mu d p.
proof.
  rewrite /Ep.
  rewrite (: (fun (x : 'a) => (mu1 d x * (b2r (p x))%xr)) = (d ** (fun x => (p x)%xr))) //.
  have ir : is_real (d ** fun (x : 'a) => (p x)%xr) by apply is_real_sM.
  rewrite muE.
  apply xsum_eq => x /=.
  by case (p x) => hp.
qed.

(* -------------------------------------------------------------------- *)
lemma Ep_fin ['a] J (d : 'a distr) f : 
  uniq J => 
  (forall (x : 'a), mu1 d x <> 0%xr => x \in J) =>
  Ep d f = BXA.big predT (d ** (to_pos f)) J.
proof.
  move=> uJ hJ; rewrite Ep_pos /Ep /=.
  apply (xsum_fin _ _ uJ).
    by move=> a //=; case (mu1 d a = 0%xr) => [-> | /hJ].
  move => * /=; apply pxmul_ge0; [ simplify; apply ge0_mu | apply ge0_pos].
qed.

(* -------------------------------------------------------------------- *)
lemma Ep_dnull ['a] f : Ep dnull<:'a> f = 0%xr.
proof. by rewrite (Ep_fin []) // => x; rewrite dnull1E. qed.

(* -------------------------------------------------------------------- *)
lemma Ep_dunit ['a] (x : 'a) f : Ep (dunit x) f = (f x)%pos.
proof. 
  rewrite (Ep_fin [x]) //; 1: by move=> x'; rewrite dunit1E /#.
  by rewrite BXA.big_seq1 /( ** ) /= dunit1E.
qed.

(* -------------------------------------------------------------------- *)
(* lemma EP_E ['a] (d : 'a distr) (f : 'a -> xreal) :
     is_real (d ** f)
  => summable (to_real (d ** f))
  => Ep d f = (E d (to_real (to_pos f)))%xr.
proof.
  move => rl_f smb_f; rewrite /Ep xsum_fin_sum // //=.
  apply/is_real_pos/rl_f.
  apply/summable_real_pos/smb_f.
  apply: eq_sum => x /=; rewrite to_posMl; first by apply ge0_mu.
  rewrite to_real_md RField.mulrC //.
qed.*)

(* -------------------------------------------------------------------- *)
lemma Ep_dlet (d : 'a distr) (F : 'a -> 'b distr) f : 
  Ep (dlet d F) f = Ep d (fun x => Ep (F x) f).
proof.
  rewrite /Ep //= xsum_pos to_pos_mu.
  rewrite (xsum_eq (fun (y : 'b) => xsum (fun (x : 'a) => ((mu1 d x * mu1 (F x) y) * f y)%pos ))).
  + move => b //=; rewrite dlet1E.
    pose w a := (mu1 d a * mu1 (F a) b).
    have sum_mus : xsummable w.
      by rewrite /w //=; apply xsummable_mu1_wght; exists 1%r; move => a //=.
    have ir_mus : is_real w.
      by rewrite /is_real /w => a //=; rewrite -(to_real_is_real (mu1 d a)) // -(to_real_is_real (mu1 (F a) b)) //.
    have ->: w = to_pos w.
      apply fun_ext => x; rewrite /w /=.
      by rewrite to_pos_pos /= // pxmul_ge0; apply ge0_mu.
    rewrite -xsum_scale_mdr; first by apply ge0_pos.
    apply xsum_eq => x /=.
    rewrite (to_posMl _ (f b)); first by apply/pxmul_ge0/ge0_mu/ge0_mu.
    rewrite /w to_pos_pos //; apply/pxmul_ge0/ge0_mu1/ge0_mu1.
  rewrite xsum_exchange //=.
  apply xsum_eq => a //=.
  rewrite -xsum_pos -xsum_scale_mdl; first by apply ge0_mu1.
  apply xsum_eq => x /=.
  by rewrite mulmA.
qed.

(* -------------------------------------------------------------------- *)
lemma Ep_dmap (d:'a distr) (F: 'a -> 'b) (f: 'b -> xreal) : 
  Ep (dmap d F) f = Ep d (fun x => f (F x)).
proof.
  rewrite (Ep_pos d) /dmap Ep_dlet; apply eq_Ep => x _ /=; apply Ep_dunit.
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
  rewrite (Ep_fin (undup s)) 1:undup_uniq.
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

lemma Ep_dbiased (p : xreal) (f : bool -> xreal) :
  0%xr <= p <= 1%xr => Ep (dbiased p) f = p * to_pos (f true) + (1%xr - p) * to_pos (f false).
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
    xsum (fun(i:int) => if 0 < i then Distr.mu d (fun(x)=> i <= x) else 0%xr).
proof.
  rewrite Ep_pos (eq_Ep _ _ (fun (i : int) => if 0 <= i then i%xr else 0%xr)). 
    move => x hx /=; by case (0 <= x) => hc; [by rewrite to_pos_pos; smt() | by smt()].
  rewrite /Ep (xsum_eq (fun (a : int) => xsum (fun (i) => mu1 d a * if 0 <= a then
             (if 0 < i <= a then 1%xr else 0%xr) else 0%xr))).
    move => a /=.
    case (0 <= a) => ha.
      have ->: a%xr = xsum (fun (i : int) => if 0 < i <= a then 1%xr else 0%xr).
        rewrite (xsum_fin (range 1 (a+1))); first by apply range_uniq.
          move => x /=.
          case (0 < x <= a) => hx hd /=; by apply mem_range; by smt().
          move => x hx /=; smt().
        rewrite (BXA.eq_big_int _ _ _ (fun _=>1%xr)).
          move => i hi /=; smt().
        rewrite bigi_const_mul; by smt().
      by rewrite xsum_scale_mdl.
    by smt(xsum_0).
  rewrite xsum_exchange /=.
  apply xsum_eq => i /=.
  case (0 < i) => hi /=; last by apply xsum_0 => a /= //.
  rewrite muE.
  apply xsum_eq => a /=.
  case (i <= a) => hia /=; last by trivial.
  have -> /= //: 0 <= a by smt().
qed.

lemma Ep_tail_sum: forall (d : 'a distr) (f : 'a -> int),
    Ep d ((%xr) \o f) =
    xsum (fun(i:int)=> if 0 < i then Distr.mu d (fun x=> i <= (f x)) else 0%xr).
proof.
  move => d f.
  rewrite (eq_Ep _ _ (fun i => (fun (i : int) => i%xr) (f i))); first by trivial.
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
  rewrite /Ep /(`|`) /=.
  case: (forall (x : 'a), x \in d => b x) => [hall | /negb_forall [x //= /negb_imply [/supportP mux nbx]]].
  + apply xsum_eq. move => a //=.
    case (a \in d); first by move => ha; rewrite (hall _ ha) //=.
    move => /supportPn -> //=.
  apply (xsum_oo _ _) => //=.
  exists x.
  rewrite nbx /( **) //=.
  by smt(ge0_mu). 
qed.

op En (d : 'a distr) (f : 'a -> xreal) = Ep d ((-) f).

op E (d : 'a distr) (f : 'a -> xreal) = if (xsummable (d ** to_pos f) \/ xsummable (d ** to_pos ((-) f)) ) then Ep d f - En d f else 0%xr.
op E' (d : 'a distr) (f : 'a -> xreal) = Ep d f - En d f. (* TODO which one is better? *)

