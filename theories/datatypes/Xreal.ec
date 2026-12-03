require import AllCore RealSeries List Set List StdBigop.  
require import StdOrder FinType.
require Subtype Bigop.
import Bigreal Bigint RealOrder.

(* -------------------------------------------------------------------- *)
(* Definition of R+                                                     *)

abstract theory MonoidD.
  clone include Monoid 
    rename "idm" as "zero"
    rename "iteropE" as "iteraddE". 

  op ( * ) : t -> t -> t.

  clone export Monoid as MulMonoid with 
    type t <- t,
    op ( + ) <- ( * )
    rename "idm" as "one"
    rename "add0m" as "mul1m"
    rename "addm0" as "mulm1"
    rename "add" as "mul"
    rename "iteropE" as "itermulE". 

  axiom one_neq0 : one <> zero.

  lemma mulmACA: interchange ( * ) ( * ).
  proof. by move=> x y z t; rewrite -!mulmA (mulmCA y). qed.

  lemma addm0_simpl x : x + zero = x by apply addm0.
  lemma add0m_simpl x : zero + x = x by apply add0m.
  lemma mul1m_simpl x : one * x = x by apply mul1m.
  lemma mulm1_simpl x : x * one = x by apply mulm1.

  hint simplify addm0_simpl, add0m_simpl, mul1m_simpl, mulm1_simpl.

  
end MonoidD.

abstract theory MonoidDI. (* With extended reals, injectivity and distributivity are lost *)
  clone include MonoidD.

  axiom mul0m: left_zero zero ( * ).
  lemma mulm0: right_zero zero ( * ) by move=> x; rewrite mulmC mul0m.

  lemma mul0m_simpl x : zero * x = zero by apply mul0m.
  lemma mulm0_simpl x : x * zero = zero by apply mulm0.
  hint simplify mul0m_simpl, mulm0_simpl.

end MonoidDI.


(* -------------------------------------------------------------------- *)
(* Definition of R+oo *)

theory Rpbar.

type xreal = [xr of real | oo | Noo ].

abbrev (%xr) = xr.

theory IntNotation.
abbrev (%xr) (i:int)  = i%r%xr.
end IntNotation. export IntNotation.

theory BoolNotation.
abbrev (%xr) (b:bool)  = (b2r b)%xr.
end BoolNotation. export BoolNotation.

(* -------------------------------------------------------------------- *)
abbrev ('0) = 0.0%xr.
abbrev ('1) = 1.0%xr.

op xadd (x y : xreal) =
  with x = xr x, y = xr y => (x + y)%xr
  with x = Noo , y = _ => Noo
  with x = _ , y = Noo => Noo
  with x = _, y = oo   => oo
  with x = oo , y = _  => oo.

op xopp (x : xreal) =
  with x = xr x => (- x)%xr
  with x = oo   => Noo
  with x = Noo  => oo.

op xsub (x y : xreal) = xadd x (xopp y).
  
op xmul (x y : xreal) =
  with x = xr x, y = xr y => (x * y)%xr
  with x = oo , y = oo   => oo
  with x = Noo , y = Noo => oo
  with x = oo , y = Noo  => Noo
  with x = Noo , y = oo  => Noo
  with x = xr x, y = oo  => if x = 0.0 then 0.0%xr else if 0.0 < x then oo else Noo
  with x = oo, y = xr y  => if y = 0.0 then 0.0%xr else if 0.0 < y then oo else Noo
  with x = xr x, y = Noo => if x = 0.0 then 0.0%xr else if 0.0 < x then Noo else oo
  with x = Noo, y = xr y => if y = 0.0 then 0.0%xr else if 0.0 < y then Noo else oo.

op xinv (x : xreal) = 
  with x = xr x => (inv x)%xr
  with x = oo   => oo
  with x = Noo  => Noo.  (* Does this make sense *)

abbrev ( + ) = xadd.
abbrev ( - ) x y = xsub x y.
abbrev ( * ) = xmul.

abbrev (/) (x y : xreal) : xreal = x * xinv y.

op to_real (x:xreal) = 
  with x = xr y => y
  with x = oo => 0.0
  with x = Noo => 0.0.

op is_real (x:xreal) = 
  with x = xr _  => true
  with x = oo    => false
  with x = Noo   => false.

op is_oo (x:xreal) = 
  with x = xr _ => false
  with x = oo   => true
  with x = Noo  => false.

op is_Noo (x:xreal) = 
  with x = xr _ => false
  with x = oo   => false
  with x = Noo  => true.

op is_inf (x:xreal) = ! (is_real x).
  
op xle (x y : xreal) = 
  with x = xr x, y = xr y => x <= y
  with x = _, y = oo  => true 
  with x = Noo, y = _ => true
  with x = oo, y = _  => false
  with x = _, y = Noo => false.

op xlt (x y : xreal) = 
  with x = xr x, y = xr y => x < y
  with x = oo, y = _  => false
  with x = _, y = oo  => true
  with x = _, y = Noo => false
  with x = Noo, y = _ => true.

abbrev (<=) = xle.
abbrev (<) = xlt.

lemma lt_xr x y : x < y <=> x <> y /\ x <= y by smt().

(* -------------------------------------------------------------- *)

clone include MonoidDI with 
  type t <- xreal,
  op zero <- 0%xr,
  op MulMonoid.one  <- 1%xr,
  op ( + ) <- xadd,
  op ( * ) <- xmul
  proof *.
realize Axioms.addmA.
  move => x y z.
  (* case x; by case y; by case z; by smt(RField.addrA). *)
  case x. move => x.
  case y. move => y.
  case z => /=; first by exact: RField.addrA.
  by trivial. by trivial.
  case z; by trivial.
  case z; by trivial.
  case y; by case z; by trivial.
  case y; by case z; by trivial.
qed.
realize Axioms.addmC.
  move => x y.
  case x. move => x.
  case y. move => y /=; first by exact: RField.addrC.
  by trivial. by trivial.
  case y; by trivial.
  case y; by trivial.
qed.    
realize Axioms.add0m by move => x; case x; by trivial.
realize MulMonoid.Axioms.mulmA.
  move => x y z.
  case x. move => x.
  case y. move => y.
  case z => /=; first by exact: RField.mulrA.
  case (y = 0%r) => y0 /=; first by smt().
  case (x = 0%r) => x0 /=; first by smt().
  have -> /=: x * y <> 0%r by smt().
  case (0%r < y) => hy; rewrite x0 /=; by case (0%r < x) => hx; smt().
  case (0%r < x) => hx; smt().
  case z; by smt().
  case z; by smt().
  case z; by smt().
  case z; by smt().
qed.    
realize MulMonoid.Axioms.mulmC.
  move => x y.
  case x. move => x.
  case y => /=; first by exact: RField.mulrC.
  by trivial. by trivial.
  case y; by trivial.
  case y; by trivial.
qed.
realize MulMonoid.Axioms.mul1m by move => x; case x; by trivial.
realize one_neq0 by trivial.
realize mul0m by move => x; case x; by trivial.

lemma xmulzA (x y z : xreal): x * y * z = x * (y * z) by rewrite mulmA //.

lemma xmulmDl (x y z : xreal): (0%xr <= x) => (0%xr <= y) => (x + y) * z = x * z + y * z.
proof.
  case x => [x hx|hx|hx]; last by trivial.
  case y => [y hy|hy|hy]; last by trivial.
  case z => /=; first by exact: RField.mulrDl.
  case (x = 0%r) => hx0 /=; by case (y = 0%r) => hy0 /=; by smt().
  case (x = 0%r) => hx0 /=; by case (y = 0%r) => hy0 /=; by smt().
  case z => /=; by smt().
  case y => [y hy|hy|hy] /=; last by trivial.
  case z => /=; by smt().
  case z => /=; by smt().
qed.

lemma xmulmDr (x y z : xreal): (0%xr <= x) => (0%xr <= y) => z * (x + y) = z * x + z * y
   by rewrite mulmC !(mulmC z); apply xmulmDl.

lemma mulmDl (x y : xreal) (z : real): 0%r <= z => (x + y) * z%xr = x * z%xr + y * z%xr.
proof.
  move => hz.
  case x => [x| |].
  case y => [y| |] /=; first by exact: RField.mulrDl.
  case (z = 0%r) => ? /=; smt().
  case (z = 0%r) => ? /=; smt().
  case y => [y| |] /=; by case (z = 0%r) => ? /=; smt().
  case y => [y| |] /=; by case (z = 0%r) => ? /=; smt().
qed.

lemma mulmDr (x y : xreal) z: (0%r <= z) => z%xr * (x + y) = z%xr * x + z%xr * y
  by rewrite mulmC !(mulmC z%xr); apply mulmDl.

lemma xmulmDl_le (x y z : xreal): x * z + y * z <= (x + y) * z.
proof.
  case z => [z |  | ]; [ |by case x => [x | |]; by case y => [y | |]; by smt() | ].
    case x => [x| |].
    case y => [y| |] /=; first by rewrite RField.mulrDl.
    case (z = 0%r) => ? /=; smt().
    case (z = 0%r) => ? /=; smt().
    case y => [y| |] /=; by case (z = 0%r) => ? /=; smt().
    case y => [y| |] /=; by case (z = 0%r) => ? /=; smt().
  case x => [x| |]; by case y => [y| |] /=; by smt().
qed.

lemma xmulmDr_le (x y z : xreal): z * x + z * y <= z * (x + y).
proof.
  by rewrite mulmC !(mulmC z); apply xmulmDl_le.
qed.

lemma gt_Noo x y: Noo < x => Noo < y => Noo < x + y by case x; case y; trivial.

lemma sum_oo x : Noo < x => oo + x = oo by case x; trivial.

lemma pxmul_ge0 x y: 0%xr <= x => 0%xr <= y => 0%xr <= x * y by move => hx hy; smt().

(* -------------------------------------------------------------- *)

lemma xopprD (x y : xreal): is_real x => is_real y => xopp (x + y) = (xopp x) - y.
proof.
  case x => [x hx | hx | hx]; [| by trivial |  by trivial].
  case y => [y hy /=| hy | hy]; [| by trivial |  by trivial].
  by rewrite Real.RField.opprD.
qed.

lemma xopprB (x y : xreal): is_real x => is_real y => xopp (x - y) = y - x.
proof.
  case x => [x hx | hx | hx]; [| by trivial |  by trivial].
  case y => [y hy /=| hy | hy]; [| by trivial |  by trivial].
  rewrite xopprD; [apply hx| smt() |].
  by smt().
qed.

lemma is_real_xopp (x : xreal) : is_real x => is_real (xopp x) by smt().

lemma xoppDx (x : xreal) : is_real x => xopp x + x = 0%xr by smt().

lemma xoppxD (x : xreal) : is_real x => x + xopp x = 0%xr by smt().

hint simplify is_real_xopp, xoppDx, xoppxD, xopprB.

(* -------------------------------------------------------------- *)

lemma xinvr_ge0 x: 0%xr <= x => 0%xr <= xinv x.
proof.
  case x => [/= x hx|_ |]; 2, 3: by trivial.
  by apply/invr_ge0/hx.
qed.

lemma xinvr_gt0 x: 0%xr < x => 0%xr < xinv x.
proof.
  case x => [/= x hx|_ |]; 2, 3: by trivial.
  by apply/invr_gt0/hx.
qed.

lemma xdivrr x: 0%xr < x < oo => x / x = 1%xr.
proof.
  case x => [/= x hx| |]; 2,3 : by trivial.
  rewrite Domain.divrr /#.
qed.

lemma xinvr x: 0%xr < x < oo => xinv x * x = 1%xr.
proof.
  case x => [/= x hx| |]; 2,3 : by trivial.
  rewrite Domain.divrr /#.
qed.

(* -------------------------------------------------------------- *)

lemma xlexx x : x <= x.
proof. by case: x. qed.

lemma xlexoo x : x <= oo.
proof. by case: x. qed.

lemma xlexx_simpl x y : x = y => x <= y = true.
proof. by move=> ->; rewrite xlexx. qed.

lemma xlexoo_simpl x : x <= oo = true.
proof. by case: x. qed.

hint simplify xlexx_simpl, xlexoo_simpl.

lemma xltxx x : !x < x.
proof. by case: x. qed.

lemma xltxx_simpl x y : x = y => x < y = false.
proof. by move=> ->; rewrite xltxx. qed.

hint simplify xltxx_simpl.


lemma xle_trans (y x z : xreal) : x <= y => y <= z => x <= z.
proof. case: z => //; case: y => //; case: x => //= x y z; first by exact: ler_trans. qed.

lemma xlt_le_trans (y x z : xreal) : x < y => y <= z => x < z.
proof. case: z => //; case: y => //; case: x => //= x y z; first by exact: ltr_le_trans. qed.

lemma xle_lt_trans (y x z : xreal) : x <= y => y < z => x < z.
proof. case: z => //; case: y => //; case: x => //= x y z; first by exact: ler_lt_trans. qed.

lemma xle_tot (x y : xreal) : x <= y \/ y <= x.
proof. case: x => //; case: y => //= x y; first by exact: ler_total. qed.

lemma xle_antisym (x y : xreal) : x <= y => y <= x <=> x = y.
proof. case: x => //; case: y => //= x y; first by smt(ler_asym). qed.
  
lemma xle_le  (a b : real) : a%xr <= b%xr <=> a <= b.
proof. by []. qed.    

lemma nxlt_xle (x y : xreal) : !(y < x) <=> x <= y.
proof.
  case: x => //; case y => //; move => x y.
  case: (xle_tot x%xr y%xr) => //;  by smt().
qed.

lemma xle_nxlt (x y : xreal) : x <= y => !(y < x).
proof.
  case: x => //; case y => //; move => x y.
  by move=> *; case: (xle_tot x%xr y%xr) => //; smt().
qed.

lemma xle_eps (x y : xreal) :
  (forall eps, 0%r < eps => x <= y + eps%xr) => x <= y.
proof.
  move=> h.
  case: x h => [rx |  | ] h.
  - case: y h => [ry | |] h.
    + rewrite -nxlt_xle //=; apply contraT => *.
      have := h ((rx - ry) / 2%r) _; by smt().
    + by [].
  - smt().
  - smt().
  - smt().
qed.

lemma xle_add_r x y : 0%xr <= y => x <= x + y.
proof. case: x => [x| |] //=; smt(). qed.

lemma xle_add_l x y : 0%xr <= y => x <= y + x.
proof. rewrite addmC; apply xle_add_r. qed.
 
lemma xle_rle (x y : real) : x <= y => x%xr <= y%xr by trivial.

lemma xler_add2r (x:real) (y z : xreal) : y + x%xr <= z + x%xr <=> y <= z.
proof. case: z => // ; case: y => //= y; smt(). qed.

lemma xler_add2l (x:real) (y z : xreal) : x%xr + y <= x%xr + z <=> y <= z.
proof. rewrite !(addmC x%xr); apply xler_add2r. qed.

lemma xler_addr (x y z : xreal) : y <= z => y + x <= z + x.
proof. case x => // x; by smt(xler_add2r). qed.

lemma xler_addl (x y z : xreal) : y <= z => x + y <= x + z.
proof. case x => // x; first by apply xler_add2l. smt(). smt(). qed.

lemma xler_add (x y z t : xreal) : x <= y => z <= t => x + z <= y + t.
proof. by move=> /(xler_addr z) h1 /(xler_addl y); apply xle_trans. qed.

lemma xltr_addr (x y z : xreal): is_real x => y < z => y + x < z + x.
proof.
  case x => [x hx | hx | hx]; [| trivial | trivial].
  case y => [y | |]; [| by smt() | by smt()].
  case z => /= [z hyz | |]; [ | by trivial | by trivial].
  apply ltr_le_add; [by apply hyz | by trivial].
qed.

lemma xltr_addl (x y z : xreal): is_real x => y < z => x + y < x + z.
proof.
  move => hx hyz; rewrite addmC (addmC x) xltr_addr; [apply hx | apply hyz].
qed.

lemma xlt_le_add (x y z t : xreal): is_real z => x < y => z <= t => x + z < y + t.
proof.
  move => hz hxy hzt.
  apply (xlt_le_trans (y + z)).
  apply/xltr_addr/hxy/hz.
  apply/xler_addl/hzt.
qed.

lemma xler_pmul2l (x:real) : 0%r < x => 
  forall (y z : xreal),
  x%xr * y <= x%xr * z <=> y <= z.
proof.
  move=> hx y z; case: z => // [z| |]; case: y => // [y| | | y | | y |] /=; by smt(ler_pmul2l).
qed.

lemma xler_wpmul2l (x : real) (y z : xreal) : 0%r <= x =>
  y <= z => x%xr * y <= x%xr * z.
proof.
  move => hx; case: z => // [z| |]; case: y => // [y| | |] /=; by smt(ler_wpmul2l).
qed.

lemma xler_pmul2r (x:real) : 0%r < x => 
  forall (y z : xreal),
  y * x%xr <= z * x%xr <=> y <= z.
proof.
  move=> hx y z; case: z => // [z| |]; case: y => // [y| | |y| |y|] /=; by smt(ler_pmul2r).
qed.

lemma xler_wpmul2r (x : real) (y z : xreal) : 0%r <= x =>
  y <= z => y * x%xr <= z * x%xr.
proof.
  move => hx; case: z => // [z| |]; case: y => // [y| | |] /=; by smt(ler_wpmul2r).
qed.

lemma xler_mulr (x y z : xreal) : 0%xr <= x => y <= z => y * x <= z * x.
proof. case x => // x hx; by smt(xler_wpmul2r). qed.

lemma xler_mull (x y z : xreal) : 0%xr <= x => y <= z => x * y <= x * z.
proof. case x => // x hx; by smt(xler_wpmul2l). qed.

lemma xler_mul (x y z t : xreal) : 0%xr <= y => 0%xr <= z => x <= y => z <= t => x * z <= y * t.
proof.
  move => hy hz hxy hzt.
  apply (xle_trans (y * z)); by smt(xler_mulr xler_mull).
qed.

lemma ler_pimulr x y: 0%xr <= y => x <= 1%xr => y * x <= y.
proof.
  case y => /= [y hy| |]; [| by trivial | by trivial].
  case x => /= [x hx| |]; [| by trivial | by smt()].
  apply ler_pimulr; [by apply hy | by apply hx].
qed.

lemma xler_md x y c : (0%r <= c) => ((0%r < c) => x <= y) => c%xr * x <= c%xr * y.
proof.
  move=> hc hxy.
  case (0%r < c) => hc0; first by apply/xler_mull; smt().
  have -> //: c = 0%r by smt().
qed.

lemma xler_subr_addl x y z: (is_real y \/ is_real z) => x <= y - z <=> z + x <= y.
  case x => [x| |].
  case y => [y| |].
  case z => [z| |] /=; by smt(ler_subr_addl).
  case z => [z| |] /=; by smt().
  case z => [z| |] /=; by smt().
  case y => [y| |]; by case z => [z| |] /=; by smt().
  case y => [y| |]; by case z => [z| |] /=; by smt().
qed.

lemma mulf_eq0 x y : x * y = 0%xr <=> x = 0%xr \/ y = 0%xr. 
proof.
  split; [ by case (x = 0%xr) => />; smt() | by case].
qed.

op minxr (x y : xreal) : xreal = if x <= y then x else y.
op maxxr (x y : xreal) : xreal = if x <= y then y else x.

(* -------------------------------------------------------------- *)
op to_pos (x : xreal) = if x < 0%xr then 0%xr else x.
abbrev (%pos) = to_pos.

lemma to_pos_pos x : 0%xr <= x => to_pos x = x.
proof.
  move => hx. rewrite /(to_pos).
  by have ->: ! x < 0%xr by smt().
qed.

lemma to_pos_le x : x <= x%pos by smt().

lemma pos0 : 0%xr%pos = 0%xr by rewrite to_pos_pos.

lemma ge0_pos x : 0%xr <= to_pos x.
proof.
  case x => [x| |]; [
    case (x < 0%r) => hx; [rewrite /to_pos /= hx // | rewrite /to_pos /= hx /=; smt()]
    | done | done].
qed.

hint simplify pos0 , ge0_pos.

lemma to_pos_real x : x%xr%pos = (pos (fun x => x) x)%xr by smt().

lemma to_pos_idemp x : x%pos%pos = x%pos.
proof.
  case (x < 0%xr) => h0; first by rewrite /to_pos h0.
  congr; apply to_pos_pos; by smt().
qed.

lemma md_realP (c : real) (x : xreal) :
  is_real (c%xr * x) <=> c = 0%r \/ is_real x.
proof.
case: x => //=; case: (c = 0%r) => /= //.
- by case (0%r < c) => //.
- by case (0%r < c) => //.
qed.

lemma md_eqinfP (c : real) (x : xreal) :
  is_inf (c%xr * x) <=> 0%r <> c /\ is_inf x.
proof.
  rewrite /is_inf.
  have := md_realP c x; case: (c%xr * x) => //=.
  - by rewrite negb_and /=; case; by smt().
  - by rewrite negb_or /=; case; by smt(). 
  - by rewrite negb_or /=; case; by smt(). 
qed.

lemma to_real_md (c : real) (x : xreal) :
  to_real (c%xr * x) = c * to_real x.
proof. by case: x => //= ; case: (c = 0%r); smt(). qed.

lemma is_real_le x y : 0%xr <= x <= y => is_real y => is_real x.
proof. by case: x y => [x| |] [y| |]; smt(). qed.

lemma is_realZ p x : p <> 0%r => is_real (p%xr * x) = is_real x.
proof. by case: x; smt(). qed.

lemma is_realD x y : is_real (x + y) <=> is_real x /\ is_real y.
proof. by case: x y => [x| |] [y| |]. qed.

lemma is_realM x y : is_real (x * y) => is_real x \/ is_real y.
proof. by case: x y => [x| |] [y| |]. qed.

lemma to_realP x : 0%r <= to_real x%pos.
proof. case (x < 0%xr) => // /=; smt(). qed.

lemma to_realD (x y : xreal) : 
  is_real x => is_real y =>
  to_real (x + y) = to_real x + to_real y.
proof. by case: x y => [x| |] [y| |]. qed.

lemma to_realM (x y : xreal) : 
  to_real (x * y) = to_real x * to_real y.
proof. case: x y => [x| |] [y| |] //; by smt(). qed.

end Rpbar. export Rpbar.

(* -------------------------------------------------------------------- *)
(* Conditional xreal: [b `|` x] is [x] when [b] holds, [oo] otherwise   *)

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

theory Lift.

  abbrev ( + ) (f1 f2 : 'a -> xreal) = 
    fun (x : 'a) => f1 x + f2 x.

  abbrev ( * ) (f1 f2 : 'a -> xreal) = 
    fun (x : 'a) => f1 x * f2 x.

  abbrev ( - ) (f : 'a -> xreal) =
    fun (x : 'a) => xopp (f x).
  
  op is_real ['a] (f : 'a -> xreal) = 
    forall x, is_real (f x).

  op is_inf ['a] (f : 'a -> xreal) = 
    forall x, !is_real (f x).

  op to_real ['a] (f : 'a -> xreal) = 
    fun x => to_real (f x).

  op to_pos (f : 'a -> xreal) =
    fun x => to_pos (f x).

  lemma to_pos_instance f (x : 'a) : to_pos f x = to_pos (f x) by trivial.

  lemma to_posMl (c : xreal) x : 0%xr <= c => to_pos (c * x) = c * to_pos x.
  proof.
    move => hc.
    case (x < 0%xr) => hx; rewrite /to_pos hx /=; smt().
  qed.

  lemma to_pos_idemp (f : 'a -> xreal) : to_pos (to_pos f) = to_pos f.
  proof.
    by apply fun_ext => x; rewrite !to_pos_instance to_pos_idemp.
  qed.

  lemma is_realPn ['a] (f : 'a -> xreal) :
    !is_real f <=> exists x, !is_real (f x).
  proof.
  split.
  - by case/negb_forall=> /= y fyE; exists y; case: (f y) fyE.
  - by case=> x fxE; apply/negP => /(_ x); rewrite fxE.
  qed.

  lemma is_realPn_pos (f : 'a -> xreal) :
    ! is_real (to_pos f) <=> exists x, f x = oo.
  proof.
  split.
  - case/negb_forall=> /= y fyE; exists y; move: fyE.
    rewrite to_pos_instance; case (f y) => fy; [smt() | trivial | smt()].
  - by case=> x fxE; apply/negP => /(_ x); rewrite to_pos_instance to_pos_pos fxE //.  
  qed.
    
  lemma eq_is_real ['a] (f g : 'a -> xreal) :
    (forall (x : 'a), f x = g x) => 
    is_real f = is_real g.
  proof. move=> h; congr; apply/fun_ext/h. qed.

  lemma eq_to_real ['a] (f g : 'a -> xreal) : 
    (forall (x : 'a), f x = g x) => 
    to_real f = to_real g.
  proof. move=> h; congr; apply/fun_ext/h. qed.

  lemma is_real_le (f g : 'a -> xreal) : (forall (x : 'a), 0%xr <= f x <= g x) =>
     is_real g => is_real f.
  proof. move=> hfg hg x; apply/(is_real_le _ (g x)); [apply/hfg | apply/hg]. qed.

  lemma is_realZ ['a] c (f : 'a -> xreal) : 0%r <> c => is_real (fun x => c%xr * f x) <=> is_real f
    by move => hc; split => h x; have := h x; by rewrite is_realZ //; first by smt().

  lemma is_realD ['a] (f1 f2 : 'a -> xreal) :
    is_real (f1 + f2) <=> (is_real f1 /\ is_real f2).
  proof.
    rewrite /is_real; split.
    + by move=> h; split => x; have /is_realD := h x.
    by move=> [h1 h2] x; apply /is_realD; move: (h1 x) (h2 x).
  qed.

  (* lemma is_realM ['a] (f1 f2 : 'a -> xreal) :
    is_real (f1 * f2) <=> (is_real f1 /\ is_real f2).
  proof.
    rewrite /is_real; split.
    + move=> h; split => x; have /is_realM := h x.
    by move=> [h1 h2] x; apply /is_realM; move: (h1 x) (h2 x).
  qed.*)

  lemma is_real_rp ['a] (f:'a -> real) : is_real (fun x => (f x)%xr).
  proof. done. qed.

  lemma to_real_xr ['a] (f:'a -> real) : to_real (fun x => (f x)%xr) = f.
  proof. by apply fun_ext. qed.

  lemma to_realZ ['a] c (f: 'a  -> xreal) : 
    to_real (fun x => c%xr * f x) = fun x => c * to_real (f x).
  proof. by apply fun_ext => x; rewrite /to_real /= to_realM. qed.

  lemma to_realD ['a] (f g : 'a -> xreal) : 
    is_real f => is_real g =>
    to_real (f + g) = fun x => to_real (f x) + to_real (g x).
  proof.
    rewrite /to_real; move=> h1 h2; apply fun_ext => ?.
    apply to_realD; [apply h1 | apply h2]. 
  qed.

  lemma to_realM ['a] (f g : 'a -> xreal) : 
    to_real (f * g) = fun x => to_real (f x) * to_real (g x).
  proof. rewrite /to_real; apply fun_ext => ?; apply to_realM. qed.

  lemma is_real_pos (f : 'a -> xreal) : is_real f => is_real (to_pos f) by smt().

  lemma to_real_instance f (x : 'a) : to_real f x = to_real (f x) by trivial.

  lemma fxler_addr (f1 f2 g : 'a -> xreal) : (forall x, f1 x <= f2 x) => forall x, (f1 + g) x <= (f2 + g) x.
  proof. move => hf x /=; apply xler_add; [by apply hf | by trivial]. qed.

  lemma fxler_addl (f1 f2 g : 'a -> xreal) : (forall x, f1 x <= f2 x) => forall x, (g + f1) x <= (g + f2) x.
  proof. move => hf x /=; apply/xler_addl/hf. qed.

  lemma fxler_add (f1 f2 g1 g2 : 'a -> xreal) :
    (forall x, f1 x <= g1 x) => (forall x, f2 x <= g2 x) => forall x, (f1 + f2) x <= (g1 + g2) x.
  proof.
    by move => h1 h2 x /=; apply (xle_trans (g1 x + f2 x));
      [apply/fxler_addr/h1 | apply/fxler_addl/h2].
  qed.
      
hint simplify to_real_instance, to_pos_instance.
      
end Lift. export Lift.

clone import Bigop as BXA with
  type t <= xreal,
  op Support.idm <- Rpbar.('0),
  op Support.(+) <- Rpbar.xadd,
  theory Support.Axioms <- Rpbar.Axioms.

lemma is_real_bigRX ['a] E (f : 'a -> xreal) l:
  is_real f => 
  (BRA.big E (to_real f) l)%xr = big E f l.
proof.
  move=> hf; elim: l => //= x l hrec.
  rewrite big_cons BRA.big_cons /predT /= -hrec /to_real.
  case (E x) => he; 2: by trivial.
  have := hf x; case: (f x) => //= z.
qed.

lemma bigR_to_real ['a] E (f : 'a -> real) (l : 'a list) : 
   BRA.big E (to_real (fun a => (f a)%xr)) l = BRA.big E f l.
proof.
  rewrite !(BRA.big_mkcond E).
  by apply BRA.eq_big_seq; rewrite /to_real => x /=.
qed.

lemma bigXR ['a] E (f : 'a -> real) (l : 'a list) : 
  big E (fun x => (f x)%xr) l = (BRA.big E f l)%xr.
proof. by rewrite -is_real_bigRX 1:// bigR_to_real. qed.

lemma bigXI ['a] E (f : 'a -> int) (l : 'a list) : 
  big E (fun x => (f x)%xr) l = (BIA.big E f l)%xr.
proof. by rewrite bigXR /= sumr_ofint. qed.

lemma bigiXR E (f : int -> real) (m n : int) : 
  bigi E (fun x => (f x)%xr) m n = (BRA.bigi E f m n)%xr.
proof. by apply bigXR => i /mem_range. qed.

lemma bigiXI E (f : int -> int) (m n : int) : 
  bigi E (fun x => (f x)%xr) m n = (BIA.bigi E f m n)%xr.
proof. by apply bigXI => i /mem_range. qed.

lemma big_gt_Noo ['a] (J : 'a list) (f : 'a -> xreal) P :
  (forall x, (x \in J) => Noo < f x) => Noo < big P f J.
proof.
  elim/last_ind J; first by trivial.
  move => J x hind hf.
  rewrite big_rcons /=.
  case (P x) => hP; last by apply hind => y hf'; apply hf; rewrite mem_rcons; smt().
  apply gt_Noo.
  apply hind => y hf'; apply hf; rewrite mem_rcons; smt().
  apply hf; rewrite mem_rcons //.
qed.

lemma big_oo ['a] (J : 'a list) (f : 'a -> xreal) :
  (forall x, (x \in J) => Noo < f x) => (exists (x : 'a), (x \in J) /\ f x = oo) => 
  big predT f J = oo.
proof.
  move=> hf0 [x [hj hf]]; rewrite (bigID _ _ (pred1 x)) -big_filter predTI filter_pred1.
  have [n [hn ->]]: exists n, 0 <= n /\ count (pred1 x) J = n + 1.
  + have [+ _]:= has_count (pred1 x) J; rewrite hasP; smt().
  rewrite nseqS // big_cons /predT hf /=.
  rewrite sum_oo; first by apply big_gt_Noo => y hfy; apply hf0; have ->: y = x by smt(mem_nseq); apply hj.
  rewrite sum_oo //; apply big_gt_Noo => y hfy; apply/hf0/hfy.
qed.

lemma mulr_sumr ['a] (P : 'a -> bool) (F : 'a -> xreal) (s : 'a list) x : 
  (0%xr <= x) => is_real x => x * (big P F s) = (big P (fun (i : 'a) => x * F i) s).
proof.
  case x => [x hx hrx| |]; [| by trivial | by trivial].
  apply (big_comp (fun (y : xreal) => x%xr * y)) => //=.
  rewrite /morphism_2 => y z; apply/mulmDr/hx.
qed.

lemma big_ge0 f (s : 'a list) P : (forall x, x \in s => 0%xr <= f x) => 0%xr <= big P f s.
proof.
  elim/last_ind s; trivial.
  move => s x hind hf.
  rewrite big_rcons /=.
  have h0big : 0%xr <= big P f s
    by apply hind; move => y hys; rewrite hf mem_rcons; smt().
  case (P x) => hP; last by apply h0big.
  have h0f : 0%xr <= f x by rewrite hf mem_rcons //.
  smt().
qed.

lemma big_le0 f (s : 'a list) P : (forall x, x \in s => f x <= 0%xr) => big P f s <= 0%xr.
proof.
  elim/last_ind s; trivial.
  move => s x hind hf.
  rewrite big_rcons /=.
  have h0big : big P f s <= 0%xr.
    by apply hind; move => y hys; rewrite hf mem_rcons; smt().
  case (P x) => hP; last by apply h0big.
  have h0f : f x <= 0%xr by rewrite hf mem_rcons //.
  smt().
qed.
    
lemma big_sub_le (f : 'a -> xreal) (I U : 'a list) :
  (forall x, x \in U => 0%xr <= f x) => uniq I => (forall i, mem I i => mem U i) => 
  big predT f I <= big predT f U.
proof.
  elim: I U => [| i I' IH] U.
- move=> hf _ _ /=; rewrite big_nil; apply/big_ge0/hf.
- move=> /= hf [hniI' huniqI'] hsub.
  have hiU : mem U i by apply hsub; left.
  have hp : perm_eq U (i :: rem i U) by apply perm_to_rem.
  rewrite (eq_big_perm _ _ _ _ hp) !big_cons /predT //=.
  apply xler_addl; apply IH => //=.
  + move => j hjU; apply/hf/(mem_rem i)/hjU.
  move=> j hjI'. have := hsub j _. right. done.
  rewrite (perm_eq_mem U (i :: rem i U)) //; by smt().
qed.

lemma big_le (f,g : 'a -> xreal) (P : 'a -> bool) (I : 'a list) :
    (forall a, P a => f a <= g a) => big P f I <= big P g I.
proof.
  move => h.    
  elim I.
  - by rewrite !big_nil.
  - move => a I IH.
  rewrite !big_cons; case (P a) => *; [apply xler_add; [exact (h a) | exact IH] | exact IH].
qed.

lemma ler_sum_seq (P : 'a -> bool) (F1 F2 : 'a -> xreal) (s : 'a list):
  (forall (a : 'a), a \in s => P a => F1 a <= F2 a) =>
  BXA.big P F1 s <= BXA.big P F2 s.
proof.
  elim/last_ind s => [| s x hind hF]; [ by rewrite !BXA.big_nil |].
  rewrite !BXA.big_rcons.
  have le_big : BXA.big P F1 s <= BXA.big P F2 s
    by apply hind => a hs hPa; apply hF; [by rewrite mem_rcons /=; right; apply hs | by apply hPa].
  case (P x) => hP; [| by apply le_big].
  apply xler_add.
  apply le_big.
  apply hF; [by rewrite mem_rcons; left | by apply hP].
qed.

lemma xiterop n x : 0 <= n => iterop n (+) x 0%xr = n%xr * x.
proof.
  elim/natind n => [n hn_le hn_ge | n hn_ge hind _].
  rewrite /iterop /= iteri0; [by apply hn_le | by have -> //: n = 0 by smt()].
  rewrite /iterop /= iteriS /=; [apply hn_ge |].
  case (n <= 0) => hn_le; [ have -> //: n = 0 by smt() | ].
  have ->: iteri n (fun (i : int) (y : xreal) => if i <= 0 then x else x + y) '0 = iterop n (+) x 0%xr by trivial.
  rewrite hind; first by apply hn_ge.
  have ->: (n+1)%xr = n%xr + 1%xr by smt().
  rewrite xmulmDl; [by smt() | by trivial | by rewrite addmC //].
qed.

lemma big_const_mul c s : BXA.big predT<:'a> (fun (_ : 'a) => c) s = (size s)%xr * c.
proof.
  by rewrite BXA.big_const -iteraddE xiterop; [by apply count_ge0 | by rewrite count_predT].
qed.

lemma bigi_const_mul x n m: 0 <= n <= m => (BXA.bigi predT<:int> (fun _ => x) n m) = (m-n)%xr * x.
proof.
  elim/natind m.
  (* base case *)
    move => m hm hnm.
    rewrite BXA.big_geq; by smt().
  (* inductive step *)
  move => m H1 Hind hnm.
  case (n = m+1) => hd; first by rewrite BXA.big_geq; by smt().
  (* n <> m+1 *)
  rewrite BXA.big_int_recr; first by smt().
  rewrite Hind /=; first by smt().
  case (m - n = 0) => h0.
    have -> /=: m-n = 0 by trivial.
    have ->// : m + 1 - n = 1 by smt().
  have ->: (m + 1 - n)%xr = (m - n)%xr + 1%xr by smt().
  rewrite xmulmDl; [by smt() | by trivial | by trivial].
qed.

(* -------------------------------------------------------------------- *)

op xlub (P : xreal -> bool) : xreal.

axiom xlub_ub (P : xreal -> bool) (x : xreal) :
  P x => x <= xlub P.

axiom xlub_le (P : xreal -> bool) (b : xreal) :
    (forall x, P x => x <= b) => xlub P <= b.

lemma xlub_adherent (P : xreal -> bool) (c : xreal) :
  c < xlub P => (exists b, P b /\ c < b).
proof.
  move=> hzlt.
  apply/contraT => *.
  have hub : forall x, P x => x <= c by smt().
  have := xlub_le P c hub.
  smt().
qed.

lemma xle_xlub (P : xreal -> bool) (w x : xreal) :
  P w => x <= w => x <= xlub P.
proof. by move=> *; apply (xle_trans w); [ done | exact xlub_ub]. qed.

lemma xlt_xlub  (P : xreal -> bool)  (w x : xreal) :
  P w => x < w => x < xlub P.
proof. by move=> *; apply (xlt_le_trans w); [ done | exact xlub_ub]. qed.

lemma xlub_eq (B A : xreal -> bool) :
  (forall r, A r = B r) => xlub A = xlub B.
proof. move => *. congr; apply fun_ext. done. qed.

lemma xlub_mono (P Q : xreal -> bool) :
  (forall x, P x => Q x) => xlub P <= xlub Q.
  proof. by move=> h; apply xlub_le => x /h hQx; apply xlub_ub. qed.

lemma xlub_mono_dom (A B : xreal -> bool) :
  (forall a, A a => exists b, B b /\ a <= b) => xlub A <= xlub B.
proof.
  move=> hdom; apply xlub_le => a hAa.
  have [b [hBb hab]] := hdom a hAa.
  apply (xle_trans b); [exact hab | by apply xlub_ub].
qed.

lemma xlub_set0 : xlub set0 = Noo.
proof. apply xle_antisym. apply xlub_le => //=. smt(). qed.

lemma xlub_set1 x : xlub (set1 x) = x.
proof. apply xle_antisym; [by apply xlub_le | by apply xlub_ub]. qed.

lemma xlub_top (P : xreal -> bool) : P oo => xlub P = oo.
proof. move=> hPoo; apply xle_antisym; [done | exact xlub_ub]. qed.
  
lemma xlub_xlub (A : 'a -> bool) (S : 'a -> xreal -> bool) :
  xlub ((fun a => xlub (S a)) `$` A) = xlub (bigcup A S).
proof.
  apply xle_antisym.
  - apply xlub_le => z [a [hAa ->]].
    by apply xlub_le => w hSaw; apply xlub_ub; exists a.
  - apply xlub_le => z [a [hAa hSaz]].
    apply (xle_trans (xlub (S a))); first by apply xlub_ub.
    by apply xlub_ub; exists a.
qed.

lemma xlub_prod (A: 'a -> bool) (B : 'b -> bool) (f : 'a -> 'b -> xreal):
  xlub ((fun a => xlub ((fun b => f a b) `$` B)) `$` A)  = xlub ((fun (p : 'a * 'b) => f p.`1 p.`2) `$` (Set.(`*`) A B)).
proof.
  rewrite xlub_xlub prod_eq_bigcup bigcup_image //=.
  congr; rewrite /bigcup fun_ext => r.
  apply eq_iff; split.
  - move => [a [Aa //= /imageP [b [Bx -> ]]]].
    by exists b; rewrite /(`$`) Bx //=; exists (a,b); smt().
  - move => [b [bB /imageP [p [/imageP [a [Aa //= *]] *]]]]. 
    by exists a; rewrite /(`$`) Aa //=; exists p.`2; smt().
qed.
    
lemma xlub_addl (a : xreal) (P : xreal -> bool) :
  a + xlub P = xlub ((fun p => a + p) `$` P). 
proof.
  apply xle_antisym; last by apply xlub_le => z [p [hPp ->]] //=; apply xler_addl; apply xlub_ub.
  case: a => /=.
  + move=> ra.
    have Ecases : xlub P = oo \/ xlub P = Noo \/ exists (r : real), xlub P = r%xr by smt(). 
    case: Ecases => [Eoo | [ ENoo | [lubP Efin]]].
    * apply (xle_trans (xlub P)); first by rewrite Eoo; auto.
      apply xlub_mono_dom => x Px.
      case (0%r <= ra) => hra.
      - exists (ra%xr + x) => //=. split; [ by exists x |  ]. smt().
      - move : Px. case x => [x Px | Px | Px].
        + have : exists (b : xreal), P b /\ x%xr - ra%xr < b by apply xlub_adherent; smt().
          elim => b [Pb hxrb].
          exists (b + ra%xr).
          split; first by exists b; smt().
          smt().
        + exists oo; smt().
        + exists Noo; smt().
    * rewrite ENoo /=; smt().
      apply xler_subr_addl; first by trivial.
      apply xlub_le => x Px.
      apply xler_subr_addl; first by trivial.
      apply xlub_ub.
      exists x; rewrite Px //.
  + case (xlub P = Noo) => hlub; first by rewrite hlub /=; smt().
    have : exists x, x < xlub P by smt(). elim => x hx.
    have : exists b, P b /\ x < b by apply/xlub_adherent/hx. elim => b [Pb hb].
    apply xlub_ub; by exists b; by smt().
  + by smt().
qed.

lemma xlub_addr (a : xreal) (P : xreal -> bool) :
   xlub P + a = xlub ((fun p => p + a) `$` P).
proof.
  rewrite addmC (xlub_addl a P).
  by congr; smt(addmC).
qed.

lemma xlub_add (A B : xreal -> bool) :
  xlub A + xlub B = xlub ((fun (p : xreal * xreal) => p.`1 + p.`2) `$` (A `*` B)).
proof.
  rewrite xlub_addl.
  have ->: xlub ((fun (p : xreal) => xlub A + p) `$` B)
               = xlub ((fun p => xlub ((fun q => q + p) `$` A)) `$` B).
                + congr; apply fun_ext => q; apply eq_iff; apply exists_eq => x //=.
                 by rewrite -xlub_addr.
  rewrite xlub_xlub prod_eq_bigcup bigcup_image.
  congr; apply bigcup_eq => r //= Br; apply fun_ext => s; rewrite !imageP.
  rewrite /(`$`) /=.
  apply eq_iff_imp; split; first by elim => k hk; exists (k , r); by smt().
  smt().
qed.

lemma xlub_bigsum (f : 'a -> xreal set) (J : 'a list) :
  uniq J => (forall a, mem J a => nonempty (f a)) =>
  big predT (fun a => xlub (f a)) J =
    xlub ((fun g => big predT g J) `$` (mem J `->` f)).
elim: J => [| a J' IH].
- move=> _ _ /=.
  rewrite big_nil.
  have -> : (mem [] `->` f) = setT by rewrite /(`->`).
  have -> : (fun (g : 'a -> xreal) => big predT g []) = (fun g => 0%xr).
  - by rewrite fun_ext => g /=; rewrite big_nil.
  by rewrite image_const //= xlub_set1.  
- move=> [aU J'u] hnE.
  rewrite big_cons /predT //=.
  have * : forall (a0 : 'a), a0 \in J' => exists (a1 : xreal), f a0 a1 by smt(). 
  have * : nonempty (f a) by smt().
  rewrite IH //=.
  have * :  nonempty ((fun (g : 'a -> xreal) => big predT<:'a> g J') `$` (mem J' `->` f)).
    + exists (big predT (fun a' => choiceb (f a') witness) J').
      apply/imageP; exists (fun a' => choiceb (f a') witness); split; [| done].
      by rewrite /(`->`) => a' ha'; apply (choicebP (f a') witness); smt().
  rewrite xlub_add //=.
  congr; rewrite fun_ext => z /=; rewrite /(`$`) eq_iff //= .  
  split.
  - move=> [p]; rewrite /(`*`); move => [[fap1 [g [gg ->]]]] ->.
    exists (fun a' => if a' = a then p.`1 else g a'); rewrite /(`->`).
    split. 
    + move=> a' ha'. case: (a' = a) => [-> //= |]; by smt().
    + rewrite big_cons /=.
      congr; apply eq_big_seq => a' ha' /=. by smt().
  - move=> [g [hg ->]].
    exists (g a, big predT g J'); rewrite /(`*`) //=.
    split; [split; [smt() | exists g => //=; smt()] | by rewrite big_cons].
qed.

lemma xlub_mull (c : real) (P : xreal -> bool) :
  0%r < c =>
  c%xr * xlub P = xlub ((fun x => c%xr * x) `$` P) .
proof.
  move=> c_nneg.
  have hmul1 : (inv c)%xr * c%xr = 1%xr by smt().
  have invc_nneg: 0%r < inv c.
  rewrite /inv /=; first by apply invr_gt0; by smt().
  apply xle_antisym.
  - apply (xler_pmul2l _ invc_nneg); rewrite mulmA hmul1 //=.
    apply xlub_le => x hPx.
    apply (xle_trans ((inv c)%xr * (c%xr * x))).
    * by rewrite mulmA hmul1. 
    apply xler_mull; first by smt(invr_ge0).
    apply xlub_ub.
    by apply imageP; exists x.
  - apply xlub_le => z /imageP [x [hPx ->]] //=.
    apply (xler_pmul2l _ c_nneg). exact xlub_ub.
qed.

lemma xlub_mulr (c : real) (P : xreal -> bool) :
  0%r < c =>
  xlub P * c%xr = xlub ((fun x => x * c%xr) `$` P) .
proof.
  move=> c_nneg.
  rewrite mulmC xlub_mull //.
  by congr; smt(mulmC).
qed.    

lemma xlub_scale_mdl (c :real) (P : xreal -> bool) :
  0%r <= c => nonempty P =>
  c%xr * xlub P = xlub (( * ) c%xr `$` P). 
proof.
  case ( (c = 0%r) ) => [-> //= | hc].
  * case (empty P) => [ /empty_set0 -> | /negb_forall //= [x px hne]]; first by smt().
    rewrite /(`$`) //= (xlub_eq (set1 0%xr)).
    + by move => r //=; apply eq_iff; split; [  | move => <-; exists x]. 
    by rewrite xlub_set1.
  + move => hc_le _; have hc_lt : 0%r < c by smt().
    by exact xlub_mull.
qed.

(* xsum *)

op xsum  (s : 'a -> xreal) : xreal = xlub (big predT s `$` uniq).

lemma xsum_eq (g f : 'a -> xreal) :
  (forall a, f a = g a) => xsum f = xsum g.
proof.
  move=> hfg; apply xlub_eq => r /=.
  by apply/eq_iff; split=> [/imageP [J [huJ ->]] | /imageP [J [huJ ->]]] //=;
     apply/imageP; exists J; split=> //; apply eq_big_seq => a _ /=; rewrite hfg.
qed.

lemma xsum_le (f g : 'a -> xreal) :
  (forall a, f a <= g a) => xsum f <= xsum g.
proof.
  move=> hfg; apply xlub_mono_dom => r /imageP [J [huJ ->]].
  exists (big predT g J); split.
  - apply/imageP; exists J; split=> //.
  - by apply big_le.
qed.

lemma xsum_ge0 (f : 'a -> xreal): 0%xr <= xsum f by apply xlub_ub; exists []; trivial.

lemma xsum_inj_le (s : 'a -> xreal) (h : 'b -> 'a) :
  injective h => xsum (s \o h) <= xsum s.
proof.
  move=> hinj; apply xlub_le => z /imageP [Jb [huniqJb ->]].
  apply xlub_ub; apply/imageP; exists (map h Jb); rewrite big_map //=.
  rewrite map_inj_in_uniq //=.
  - move => x y hx hy; exact hinj. 
qed.

lemma xsum_reindex (s : 'a -> xreal) (h : 'b -> 'a) (h' : 'a -> 'b) :
  injective h => cancel h' h => xsum s = xsum (s \o h).
proof.
  move=> hinj hK.
  apply xle_antisym.
  - have h'inj : injective h' by move=> x y heq; rewrite -(hK x) -(hK y) heq.
    have {1}<- : (s \o h) \o h' = s by rewrite fun_ext /(\o) => y //=; rewrite hK.
    apply (xsum_inj_le); exact h'inj.
  - exact (xsum_inj_le s h hinj).
qed.

lemma big_le_xsum f s : uniq s => big predT<:'a> f s <= xsum f
  by move => us; apply xlub_ub; exists s; done.

lemma fun_le_xsum (x : 'a) f: f x <= xsum (fun a => f a)
  by rewrite -big_seq1 big_le_xsum //.

lemma xsum_pos (f : 'a -> xreal) : xsum f = xsum (to_pos f).
proof.
  apply xle_antisym.
    apply xlub_le.
    move => x.
    elim => s [us xbig]; rewrite xbig.
    apply (xle_trans (big predT (to_pos f) s)).
      apply big_le => a _.
      rewrite to_pos_instance.
      case (f a) => [fa | |]; [case (fa < 0%r); smt() | done | done].
    apply big_le_xsum; first by apply us.
  apply xlub_le.
  move => x.
  elim => s [us xbig]; rewrite xbig.
  rewrite xlub_ub.
  exists (filter (fun (x0 : 'a) => '0 <= f x0) s); rewrite filter_uniq /=; first by apply us.
  rewrite big_filter (big_mkcond (fun (x0 : 'a) => '0 <= f x0)) /=.
  apply eq_big; first by trivial.
  move => i _ /=.
  smt().
qed.

lemma xsum_oo (f : 'a -> xreal) : (exists a, f a = oo) => xsum f = oo.
proof.
  elim => a ha.
  apply xle_antisym => //=.
  apply xlub_ub; apply/imageP.
  by exists [a]; rewrite big_cons /predT big_nil ha.
qed.

lemma xsum_0 (f : 'a -> xreal) : (xsum f = 0%xr) <=> (forall (a : 'a), f a <= 0%xr).
  split.
  + rewrite xsum_pos; move => hf a.
    * apply (xle_trans (f a)%pos); first by exact to_pos_le.
      by rewrite -hf; apply xlub_ub; exists [a]; rewrite big_cons big_nil /predT. 
  + move => hf; apply xle_antisym.
      apply xlub_le => x.
      elim => s />*.
      apply big_le0 => a ha; apply hf.
    exact xsum_ge0.    
qed.

lemma xsum_non0 (f : 'a -> xreal) : (xsum f <> 0%xr) <=> (exists (a : 'a), 0%xr < f a).
  split.
    apply contraLR; rewrite negb_exists /=; move => hf; apply xsum_0; smt().
  elim => x hf.
  have : 0%xr < xsum f; last by smt(xsum_ge0).
  apply (xlt_le_trans (f x)); [by apply hf | by apply xlub_ub; exists [x]; rewrite big_seq1].
qed.

(*
lemma xsum_0N (f : 'a -> xreal) :
    (xsum f = 0%xr) <=> (forall (a : 'a), f a <= 0%xr).
  split.  
  + move => hf a;
    by rewrite -hf; apply xlub_ub; exists [a]; rewrite big_cons big_nil /predT. 
  + move => hfa.
    apply xle_antisym; last by apply xsum_ge0.
    apply xlub_le => x; elim => s [us hbig]; rewrite hbig big_le0 => y _; apply hfa.
qed.
*)
(*
lemma xsum_ne0 (f : 'a -> xreal) : (exists (a : 'a), f a <> 0%xr) => (xsum f <> 0%xr).
    smt(xsum_0P).
qed.

lemma xsum_ne0P (f : 'a -> xreal) : (xsum f <> 0%xr) <=> (exists (a : 'a), f a <> 0%xr).
proof. smt(xsum_0P). qed.
    *)

(* -------------------------------------------------------------------- *)
lemma xsum_fin J f : 
  uniq J => 
  (forall (a : 'a), f a <> 0%xr => a \in J) =>
  (forall (a : 'a), a \in J => 0%xr <= f a) =>
  xsum f = big predT f J.
proof.
  move => uJ fJ f0.
  apply xle_antisym.
  * apply xlub_le => x /imageP [L [uL ->]].
    rewrite (bigID _ _ (fun a => a \in J)).
    rewrite (big1_seq (fun (x0 : 'a) => ! (x0 \in J))) //=.
    + by move=>a; apply absurd; move => h; rewrite (fJ _ h).
    rewrite -big_filter.
print big_sub_le.
  apply big_sub_le; first by apply f0. exact: filter_uniq.
    by move => a /mem_filter.
  by apply xlub_ub; exists J.
qed.
  
    (* todo *)
lemma to_real_is_real (x : xreal) : is_real x => (to_real x)%xr = x.
proof. case x; smt(). qed.
  
lemma to_real_is_realF (f : 'a -> xreal) (a : 'a) : is_real f => (to_real f a )%xr = f a.
proof. smt(to_real_is_real). qed.
(*end*)

lemma is_real_xsum_pos (f : 'a -> xreal): is_real (xsum f) <=> is_real (xsum (to_pos f))
  by rewrite xsum_pos //.

lemma xsum_neq_oo (f : 'a -> xreal) :
    is_real (xsum f) <=> (is_real (to_pos f) /\ summable (to_real (to_pos f))).
proof.
  rewrite xsum_pos.
  split.
  - move=> fin.
    have ir_f: is_real (to_pos f).
      move: fin; apply contraLR => [/is_realPn_pos [a ha]].
      rewrite (xsum_oo (to_pos f)) //; first by exists a; rewrite to_pos_instance ha //.
    rewrite ir_f //=.
    have [M [ubM M_ge0]] : exists (M : real), xsum (to_pos f) = M%xr /\ 0%r <= M.
      have : 0%xr <= xsum (to_pos f) by apply xsum_ge0.
      case (xsum (to_pos f)) fin; [move => rp *; by exists (rp) | done | done ].
    exists M => J uJ.
    have //= : (BRA.big predT<:'a> (fun (i : 'a) => `|to_real (f i)%pos|) J)%xr <= M%xr.
    + rewrite -ubM -bigXR.
      apply (xle_xlub _ (BXA.big predT (to_pos f) J)).
      - apply/imageP; exists J => //.
        apply big_le => a _ //=. rewrite ger0_norm; first by exact to_realP.
        case (f a) => [r| |]; [case (0%r <= r); by smt() | done | done].
  - move => [irf [M hM]].
    have //= : xsum (to_pos f) <= M%xr.
    + apply xlub_le => x /imageP [J [uJ ->]].
      apply (xle_trans (BRA.big predT<:'a> (fun (i : 'a) => `|to_real (to_pos f) i|) J)%xr).
      + rewrite -bigXR.
        apply big_le => a _ //=.
        rewrite ger0_norm ?to_realP to_real_is_real; smt().
      simplify. exact (hM J uJ). 
    have : 0%xr <= xsum (to_pos f) by apply xsum_ge0.
    by case (xsum (to_pos f)).     
qed.


abbrev xsummable (f : 'a -> xreal) = is_real (xsum f).

lemma xsummable_summable (f : 'a -> xreal) : xsummable f => summable (to_real (to_pos f))
  by rewrite xsum_neq_oo.

lemma xsummable_cond (f : 'a -> xreal) (p : 'a -> bool):
    xsummable f => xsummable (fun (x : 'a) => if p x then f x else 0%xr).
proof.
  move => hsum. print is_real_le.
  apply (Rpbar.is_real_le _ (xsum f)); last by apply hsum.
  split; first by apply xsum_ge0. move => _.
  have ->: xsum f = xsum (to_pos f) by apply xsum_pos.
  apply xsum_le => x /=.
  case (p x) => hp; [ by apply to_pos_le | by apply ge0_pos].
qed.

lemma xsummableM_bound (k : real) (s1 s2 : 'a -> xreal) :
    0%r < k => xsummable s1 => (forall (x : 'a), 0%xr <= s2 x <= k%xr) =>
    xsummable (fun (x : 'a) => s1 x * s2 x).
proof.
  rewrite !xsum_neq_oo.
  move => hk [hreal hsum] hs2; move : hsum.
  elim => k1 hk1.
  have ge0_k1: 0%r <= k1.
    apply (ler_trans (Bigreal.BRA.big predT<:'a> (fun (i : 'a) => `|to_real (to_pos s1) i|) [])).
      rewrite Bigreal.BRA.big_nil //.
    apply hk1; by trivial.
  have hle_s1 : forall x, s1 x <= k1%xr.
    move => x.
    apply (xle_trans (s1 x)%pos); 1: by apply to_pos_le.
    have ->: (s1 x)%pos = ((fun (i : 'a) => `|to_real (to_pos s1) i|) x)%xr.
      case (s1 x < 0%xr) => /= hs10; 1 : by rewrite /to_pos hs10 //.
      rewrite !to_pos_pos; 1: by smt().
      rewrite ger0_norm; 1: by smt().
      smt().
    rewrite -Bigreal.BRA.big_seq1 /=.
    rewrite hk1 //.
  have hle: forall x, (s1 x * s2 x)%pos <= (k1%xr * k%xr)%pos.
    move => x.
    have ->: s2 x = (to_real (s2 x))%xr.
      rewrite to_real_is_real //.
      apply (Rpbar.is_real_le _ k%xr); [by apply hs2 | by trivial].
    rewrite mulmC !to_posMl; 1,2: smt().
    rewrite mulmC.
    apply xler_mul; [ by apply ge0_k1 | by smt() | | by smt()].
    smt().
  split.
    apply (is_real_le _ (to_pos (fun x => k1%xr * k%xr))) => x /=; first by apply hle.
    rewrite is_real_pos //.
  exists (k1 * k) => J hJ.
  apply (ler_trans (Bigreal.BRA.big predT<:'a> (fun (i : 'a) => `|to_real (to_pos s1) i| * k) J)).
    apply Bigreal.ler_sum => x _ /=.
    rewrite ger0_norm; 1: by smt().
    case (s1 x < 0%xr) => hs10.
      rewrite /to_pos.
      have hle_0 : s1 x * s2 x <= 0%xr.
        have ->: 0%xr = 0%xr * s2 x by trivial.
        apply xler_mulr; by smt().
      case (s2 x = 0%xr) => hs20.
        rewrite hs20 /=; apply mulr_ge0; [by apply normr_ge0 | by smt()].
      have hs2_gt : 0%xr < s2 x by smt().
      have -> /=: s1 x * s2 x < 0%xr by smt().
      apply mulr_ge0; [by apply normr_ge0 | by smt()].
    rewrite !to_pos_pos; [ by apply pxmul_ge0; by smt() | by smt() |].
    rewrite to_realM ger0_norm; 1: by smt().
    apply ler_wpmul2l; by smt().
  rewrite -Bigreal.BRA.mulr_suml.
  apply ler_wpmul2r; 1: by smt().
  apply/hk1/hJ.
qed.

lemma xsum_fin_sum (f : 'a -> xreal) :
  xsummable f => xsum f = (sum (to_real (to_pos f)))%xr.
  rewrite xsum_neq_oo.
  move => [ir sf]; rewrite /sum sf //=.
  have ->: neg (to_real (to_pos f)) = fun _ => 0%r.
    have f_nneg: forall a, 0%r <= to_real (to_pos f) a by smt(to_realP).
    + apply fun_ext => a; by smt().
  have -> /=: psum (fun (_ :'a) => 0%r) = 0%r by apply psum_eq0P; [exact summable0 | done].
  case ((xsum f) = oo); first by smt(xsum_neq_oo).
  rewrite xsum_pos; move => xsum_fin.
  have [M [ubM M_ge0]] : exists (M : real), xsum (to_pos f) = M%xr /\ 0%r <= M.
    have : 0%xr <= xsum (to_pos f) by apply xsum_ge0.
    case (xsum (to_pos f)) xsum_fin; [move => rp *; by exists rp | done | done].
  apply xle_antisym.
  - apply xlub_le => x /imageP [J [uJ ->]].
    have -> : pos (to_real (to_pos f)) = to_real (to_pos f) by apply fun_ext => a /=; smt(to_realP).
    have -> : big predT (to_pos f) J = big predT (fun a => (`|to_real (to_pos f) a|)%xr) J.
    by apply eq_big_seq => a _ //=; rewrite ger0_norm ?to_realP to_real_is_real; smt().
    rewrite bigXR //=.
    exact (ler_big_psum (to_real (to_pos f)) J sf uJ). 
  - rewrite ubM //=.
    apply ler_psum_lub => J uJ.
    rewrite (BRA.eq_big_seq _ (to_real (to_pos f))); first by smt(ger0_norm to_realP).
    have : big predT (fun x => (to_real (to_pos f) x)%xr) J <= M%xr.
    + rewrite -ubM; apply xlub_ub.
      exists J; rewrite uJ //=.
      apply eq_big_seq => a _ //=;  apply to_real_is_real; smt(). 
    by rewrite bigXR.
qed.

lemma xsumD_le (f g : 'a -> xreal) : xsum (f + g) <= xsum f + xsum g.
proof.    
  rewrite xlub_add.
  apply xlub_mono_dom => x //=.
  move => [J [uJ xs]].
  exists x => //=; rewrite imageP.
  exists (big predT f J, big predT g J); rewrite prodP //= -big_split xs //=.
  by split; exists J => //=.
qed.

lemma xsumD (f g : 'a -> xreal) :
  (forall x, 0%xr <= f x) => (forall x, 0%xr <= g x) =>
  xsum (f + g) = xsum f + xsum g.
proof.
  move => hf hg.  
  rewrite xlub_add ; apply xle_antisym.
  + apply xlub_mono_dom => x //=.
    move => [J [uJ xs]].
    exists x => //=; rewrite imageP.
    exists (big predT f J, big predT g J); rewrite prodP //= -big_split xs //=.
    simplify.
    by split; exists J => //=.
  + apply xlub_mono_dom => x //=.
    move=> /imageP [[a b] [/prodP [/imageP [I [uI ->]] /imageP [J [uJ ->]]] ->]].
    pose U := undup (I ++ J).
    exists (big predT (f + g) U).
    split.
    + exists U; split; [exact (undup_uniq _) | done ].
    + apply (xle_trans (big predT f U + big predT g U)); last by rewrite big_split.
      apply xler_add; apply big_sub_le => //=; move => *;
      [ by apply hf | by rewrite mem_undup mem_cat; by left |
        by apply hg | by rewrite mem_undup mem_cat; by right ].
qed.

lemma summable_real_pos (f : 'a -> xreal) : summable (to_real f) => summable (to_real (to_pos f)).
proof.
  elim => M hM.
  exists M => J uJ.
  apply (ler_trans (BRA.big predT<:'a> (fun (i : 'a) => `|to_real f i|) J)); last by apply hM.
  apply Bigreal.ler_sum.
  move => a _ /=.
  rewrite ger0_norm; first by smt(ge0_pos).
  case (f a < 0%xr) => hfa; rewrite /to_pos hfa /=; smt().
qed.

(* todo *)
lemma undup_nseq (n : int) (a : 'a) : undup (nseq n a) = if n <= 0 then [] else [a].
proof.
  move: n; apply natind => n nleq0 //=.
  - rewrite nseq0_le //= /#.
  - by move => IH; rewrite nseqS // //= IH mem_nseq; smt(). 
qed.

lemma undup_cat (s t : 'a list) :
  (forall x, x \in s => ! x \in t) =>
    undup (s ++ t) = undup s ++ undup t.
proof.
  elim s; first by auto.  
  move => x l IH h //=.
  case (x \in l) => hxl. rewrite mem_cat hxl //=.
  apply IH.
    move => y; case (y = x) => hyx; first by rewrite hyx h //.
    move => hy; by rewrite h /= //; by rewrite hy /= //.
  rewrite mem_cat hxl.
  have hxt : ! (x \in t); first by rewrite h // /=.
  rewrite hxt IH.
    move => y; case (y = x) => hyx; first by rewrite hyx h //.
    move => hy; by rewrite h /= //; by rewrite hy /= //.
  by [].
qed.

op concatmap (f : 'a -> 'b list) (l : 'a list) : 'b list = flatten (map f l).

lemma concatmap_nil ['a, 'b] (f : 'a -> 'b list) : concatmap f [] = [].
proof. by rewrite /concatmap. qed.

lemma concatmap_cons ['a, 'b] (f : 'a -> 'b list) (x : 'a) (s : 'a list) :
  concatmap f (x :: s) = f x ++ concatmap f s.
proof. by rewrite /concatmap /= flatten_cons. qed.

lemma unzip1_cat (s t : ('a * 'b) list) :
  unzip1 (s ++ t) = unzip1 s ++ unzip1 t.
    proof. by elim s => //= x s ih. qed.

lemma inj_pswap : injective pswap<:'a, 'b>.
proof. by move => x y heq; rewrite -(pswapK x) -(pswapK y) heq. qed.

(* end todo*)

op grid (I : 'a -> 'b list) (J : 'a list) = concatmap (fun a => map (fun b => (a,b)) (I a)) J.

lemma grid_uniq (I : 'a -> 'b list) (J : 'a list) :
  uniq J => (forall a, mem J a => uniq (I a)) =>
  uniq (grid I J).
proof.
elim: J => [| a J' IH].
- by move=> _ _ /=. 
- move=> /= [aneJ uJ] uI.
  rewrite /grid /concatmap /= flatten_cons cat_uniq.
  split.
  + apply (map_inj_in_uniq (fun b => (a,b))).
    + move=> b1 b2 b1' b2' /=. done.
   by apply (uI a).
  split. 
  + rewrite hasPn => p.
    move=> /flatten_mapP [a' [ha' /mapP [b' [hb' hpeq]]]].
    apply/negP => /mapP [b [hb /=]].
    by smt().
  by rewrite IH; smt().
qed.

lemma grid_cons (a : 'a) (I : 'a -> 'b list) (J : 'a list):
  grid I (a :: J) = map (fun b => (a,b)) (I a) ++ grid I J.
proof. by rewrite /grid /concatmap_cons. qed.    

lemma grid_filter_nil (a : 'a) (I : 'a -> 'b list) (J : 'a list) : 
    ! mem J a => filter (fun (xy : 'a * 'b) => xy.`1 = a) (grid I J) = [].
proof.
  elim J; first by done.    
  move=> x J' IH /= /negb_or [anex aniJ'].
  rewrite grid_cons filter_cat filter_map /preim //=.
  have ->: (fun (_ : 'b) => x = a) = pred0 by smt().
  rewrite filter_pred0 //=. exact (IH aniJ').
qed.

lemma filter_grid (a : 'a) (I : 'a -> 'b list) (J : 'a list) :
  uniq J =>
  mem J a =>
  filter (fun xy : 'a * 'b => xy.`1 = a) (grid I J) = map (fun b => (a,b)) (I a). 
proof.
  elim J; first by done.    
  move => x J' IH /= [aneJ uJ'] aJ.
  rewrite grid_cons filter_cat filter_map /preim.
  move:  aJ aneJ IH. case (a = x) => [<- //= | //=].
  - by move => aneJ' _; rewrite grid_filter_nil // cats0 filter_predT.
  - move => anex ainJ' xneJ' IH.
    rewrite IH // //.
    have ->:  (fun (_ : 'b) => x = a) = pred0 by smt().
  by rewrite filter_pred0 //=.
qed.

lemma grid_filter_nonempty (I : 'a -> 'b list) (J : 'a list) :
  grid I J = grid I (filter (fun a => I a <> []) J).
proof.
  elim: J => [| a J' IH] //=.
  rewrite grid_cons IH; case: (I a = []) => hIa /=; [ by rewrite hIa | by rewrite grid_cons ]. 
qed.

lemma undup_unzip1_grid (I : 'a -> 'b list) (J : 'a list) :
  uniq J =>
  (forall a, mem J a => I a <> []) =>
  undup (unzip1 (grid I J)) = J.
proof.
  elim J; first by done.
  move => a J' IH /= [aneJ uJ'] aJ.
  rewrite grid_cons unzip1_cat.
  have ->: forall l, unzip1 (map (fun (b : 'b) => (a, b)) l) = nseq (size l) a.
  + move => l; elim l => //=; first by rewrite nseq0.
    move => l ->; rewrite -nseqS; first by exact size_ge0.
    congr; smt(). 
  rewrite undup_cat.
  + move => b.
    rewrite mem_nseq -mem_undup.
    move => [sz <-].
    have aJ': forall (a0 : 'a), a0 \in J' => I a0 <> [] by move => c; have :=aJ c; case (c=a) => //=.
    by rewrite (IH uJ' aJ').  
  rewrite undup_nseq IH //.
  + move => b. have:=aJ b; case (b = a) => //=.
  have -> //= : !(size (I a) <= 0) by have //= := aJ a; case (I a) => //=; smt(size_ge0).
qed.

lemma xsum_pair (s : 'a * 'b -> xreal): xsum s = xsum (fun a => xsum (fun b => s (a, b))).
proof.
  apply xle_antisym.
  - apply xlub_le => z /imageP [J [uJ ->]].
    pose Ja := undup (map fst J).
    pose Jb a := map snd (filter (fun (p : 'a * 'b) => p.`1 = a) J).
    have uJa : forall a, uniq (Jb a).
    - move => a; rewrite /Jb map_inj_in_uniq.
      + move=> p1 p2 hp1 hp2 //= heq.
        have hp1a : p1.`1 = a by move: hp1; rewrite mem_filter => -[]. 
        have hp2a : p2.`1 = a by move: hp2; rewrite mem_filter => -[].
        by rewrite (pairS p1) (pairS p2) hp1a hp2a heq.
      + by apply filter_uniq.
    have -> : big predT s J = big predT (fun a => big predT (fun b => s (a,b)) (Jb a)) Ja.
    * rewrite (partition_big fst predT predT s J Ja (undup_uniq _)).
      + move => p Jp _ => //=; split => //=; 
        by rewrite mem_undup; apply mem_map_fst; exists p.`2; smt().
      + apply eq_big_seq => a Jaa //=.
        rewrite -big_filter /Jb.
        have -> : (fun (y : 'a * 'b) => predT y /\ y.`1 = a) = (fun (y : 'a * 'b) => y.`1 = a) by smt().
        rewrite (eq_big_seq _ (fun (y : 'a * 'b) => s (a, y.`2))).
        by move => y hy; rewrite mem_filter in hy; smt().
        by rewrite big_map //=.
    apply (xle_trans (big predT (fun (a : 'a) => xsum (fun (b : 'b) => s (a, b))) Ja)).
    * apply big_le => a _ //=. apply xlub_ub; rewrite /(`$`). exists (Jb a) => //=; by apply uJa.
    * apply xlub_ub; rewrite /(`$`). by exists Ja; split; first by apply undup_uniq. 
  - apply xlub_le => zz /imageP [J [uJ ->]].
    rewrite xlub_bigsum // => //=.
    - by move => a Ja; exists (big predT (fun b => s(a,b)) []); rewrite /(`$`); exists [].  
    apply xlub_le => z /imageP [g [/funsetP gSpec ->]].
    pose I a := choiceb (fun l => uniq l /\ g a = big predT (fun b => s (a,b)) l) [].
    have ISpec : forall a, mem J a => uniq (I a) /\
                               g a = big predT<:'b> (fun (b : 'b) => s (a, b)) (I a).
    - move=> a haJa.
      apply (choicebP (fun l => uniq l /\ g a = big predT (fun b => s (a,b)) l)). 
      by rewrite /P; have:= gSpec a haJa; rewrite /(`$`) //=.
    have I_uniq: forall a, a \in J => uniq (I a) by smt().
    have I_ix_g: forall a, a \in J => g a = big predT<:'b> (fun (b : 'b) => s (a, b)) (I a)
      by move => a ha; by rewrite ISpec //.
    (* have gSpecrid_uniq : uniq (grid I J). apply (grid_uniq _ _ uJ). gsmt(). *)
     
    have //= ->: big predT g J = big (fun a => a \in J /\ I a <> []) g J.
    + rewrite big_seq (bigID (mem J) _ (fun a => I a <> []) _) /predI /predC.
      have //= -> : big (fun a => (a \in J) /\ ! (I a <> [])) g J = 0%xr.
      - apply big1 => a [haJ hIa].
        have hIa0 : I a = [] by smt().
       by have [_ ->] := ISpec a haJ; rewrite hIa0 big_nil.
    by smt().
    rewrite -big_filter.
    have -> : filter (fun a => (a \in J) /\ I a <> []) J = filter (fun a => I a <> []) J
    by apply eq_in_filter => a haJ /=; smt().
    have //= -> : big predT g (filter (fun (a : 'a) => I a <> []) J) = big predT s (grid I J).
    + rewrite (big_pair s) //=; first by rewrite grid_uniq // //.
      rewrite grid_filter_nonempty.
      rewrite undup_unzip1_grid; first by apply filter_uniq.    
      - by move => a /mem_filter //=.
      apply eq_big_seq => a haJa /=.
      rewrite filter_grid //; first by apply filter_uniq.
      rewrite big_map I_ix_g //.
      by move: haJa; rewrite mem_filter => -[_ ->].
    apply xlub_ub; apply/imageP.
    by exists (grid I J); rewrite grid_uniq.
qed.

lemma xsum_exchange (s : 'a -> 'b -> xreal) :
  xsum (fun a => xsum (fun b => s a b)) = xsum (fun b => xsum (fun a => s a b)).
proof.
  pose t (p : 'a * 'b) := s p.`1 p.`2.
  rewrite -(xsum_pair t).
  rewrite (xsum_reindex t pswap pswap) /t /(\o) /pswap //=; [exact inj_pswap | exact pswapK |  ].
  by rewrite xsum_pair.
qed.

lemma xsum_mull (c : real) (f : 'a -> xreal):
   0%r <= c => c%xr * xsum f = xsum (fun a => c%xr * f a) .
proof.
  move => hc.
  rewrite xlub_scale_mdl; [apply hc | exists 0%xr; exists []; smt() |].
  rewrite /xsum image_comp.
  by congr; apply image_eq_in => L _ //=; exact mulr_sumr.
qed.

lemma xsum_mulr (c : real) (f : 'a -> xreal):
   0%r <= c => xsum f * c%xr = xsum (fun a => f a * c%xr) .
proof.
  move => hc.
  rewrite mulmC xsum_mull; first by apply hc.
  apply xsum_eq => a /=; rewrite mulmC //.
qed.

lemma xsum_scale_mdr (f : 'a -> xreal) (c : xreal) :
    0%xr <= c =>
    xsum (fun (x : 'a) => f x * c) = xsum f * c.
proof.
  case c => [c hc | _ | ]; [by rewrite xsum_mulr /=; [apply hc | trivial] | | by trivial].
  case (xsum f = 0%xr) => /= hxsum.
    rewrite hxsum /=; move : hxsum.
    rewrite /= xsum_0 => hxsum.
    apply xsum_0 => a /=; by smt().
  have : exists a, 0%xr < (f a) by apply/xsum_non0/hxsum.
  elim => /= x hfx.
  rewrite xsum_oo.
    exists x.
    move : hfx => /=.
    case (f x); by smt().
  have : 0%xr < xsum f by apply lt_xr; split; [by smt() | by apply xsum_ge0].
  by case (xsum f); by smt().
qed.  

lemma xsum_scale_mdl (f : 'a -> xreal) (c : xreal) :
    0%xr <= c =>
    xsum (fun (x : 'a) => c * (f x)) = c * xsum f.
proof.
  move => hc.
  rewrite mulmC.
  rewrite (xsum_eq (fun (x : 'a) => f x * c)); first by move => a /=; apply mulmC.
  apply/xsum_scale_mdr/hc.
qed.

lemma lerfin_xsum (f : 'a -> xreal) (M : real):
    (forall (J : 'a list), uniq J => BXA.big predT<:'a> f J <= M%xr) =>
    xsum f <= M%xr.
proof.
  move => hbig.
  apply xlub_le.
  move => x.
  elim => s [us] />.
  apply/hbig/us.
qed.

lemma xsum_big (F : 'a -> 'b -> xreal) (s : 'b list):
    (forall x y, y \in s => 0%xr <= F x y) => 
    xsum (fun (x : 'a) => BXA.big predT<:'b> (F x) s) =
    BXA.big predT<:'b> (fun (y : 'b) => xsum (fun (x : 'a) => F x y)) s.
proof.
  elim/last_ind s; first by rewrite BXA.big_nil xsum_0 => x /=.
  move => s x hind hs.
  rewrite BXA.big_rcons /= -hind; first by move => a b hb; rewrite hs mem_rcons /= hb.
  rewrite (xsum_pos (fun (x0 : 'a) => big predT<:'b> (F x0) s)).
  rewrite (xsum_pos (fun (x0 : 'a) => F x0 x)).
  rewrite -xsumD //.
  apply xsum_eq => a /=; rewrite BXA.big_rcons /=.
  rewrite !to_pos_pos;
    [ by rewrite big_ge0 => b hb; rewrite hs mem_rcons /= hb | by rewrite hs mem_rcons | by trivial].
qed.

lemma xsum_bool (f : bool -> xreal): xsum f = (f true)%pos + (f false)%pos.
proof.
  rewrite xsum_pos (xsum_fin [true; false]) //.
  by move => a ha; apply Bool.BoolFin.enumP.
  by rewrite BXA.big_consT BXA.big_seq1 !to_pos_instance.
qed.

