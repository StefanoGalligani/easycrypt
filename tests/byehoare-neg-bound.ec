(* Regression for the byehoare negative-bound bug.

   An ehoare judgement only bounds the expectation of the post by the
   positive part of the pre: |= {f} C {g} iff E[g] <= f%pos. Hence, from
   [pre <= bd] the rule only gets [E <= bd%pos], which is [bd] only when
   [0 <= bd]. Without that side-condition, [Pr[..] <= -1%r] (or
   [Exp[..] <= -1%xr]) would be provable from the valid judgement
   [ehoare [_ : -1%xr ==> 0%xr]].

   [byehoare] therefore always emits a fourth goal [0 <= bd] (in real for a
   probability, in xreal for an expectation), tried with [trivial]. *)
require import AllCore Distr DBool Xreal.

module M = { proc f() : bool = { return true; } }.

(* -- negative bounds: the non-negativity goal remains and is unprovable -- *)
lemma h1 &m : Pr[M.f() @ &m : false] <= -1%r.
proof.
byehoare.
+ proc; auto.
+ smt().
+ move=> &hr; smt().
(* remaining goal: 0%r <= -1%r *)
fail done.
abort.

lemma h2 &m : Exp[M.f() @ &m : 0%xr] <= (-1)%r%xr.
proof.
byehoare (_ : (-1)%r%xr ==> 0%xr).
+ proc; auto.
+ done.
+ done.
(* remaining goal: 0%xr <= (-1)%xr *)
fail done.
abort.

(* -- non-negative bounds -- *)
(* closed by trivial: no fourth goal left *)
lemma h3 &m : Pr[M.f() @ &m : false] <= 1%r.
proof.
byehoare.
+ proc; auto.
+ done.
+ by move=> &hr.
qed.

(* not closed by trivial: the fourth goal 0%r <= 1%r/2%r is left *)
lemma h3' &m : Pr[M.f() @ &m : false] <= 1%r/2%r.
proof.
byehoare.
+ proc; auto.
+ done.
+ by move=> &hr.
+ smt().
qed.

lemma h4 &m : Exp[M.f() @ &m : 0%xr] <= 1%xr.
proof.
byehoare (_ : 1%xr ==> 0%xr).
+ proc; auto.
+ done.
+ done.
qed.
