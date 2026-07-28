(** * Compatibility layer for the Rocq standard library

    The [Coq.Arith.*] compatibility files ([Plus], [Mult], [Minus], [Le],
    [Lt], [Gt], [EqNat], ...) were removed from the standard library.  This
    file re-introduces, under their historical names, the handful of lemmas
    that this development uses, so that the proof scripts below need not be
    rewritten.  Each shim has exactly the statement the old lemma had, and
    is derived from its modern [Nat.*] counterpart.

    This file also compiles with older Coq versions, where the shims simply
    shadow the identically-stated standard library lemmas. *)

Require Import Arith.
Require Import PeanoNat.
Require Import Lia.

(** ** Decidable equality on [nat] *)

Notation beq_nat := Nat.eqb (only parsing).

(** ** Order *)

Lemma le_O_n : forall n : nat, 0 <= n.
Proof. exact Nat.le_0_l. Qed.

Lemma le_n_O_eq : forall n : nat, n <= 0 -> 0 = n.
Proof. lia. Qed.

Lemma le_n_Sn : forall n : nat, n <= S n.
Proof. exact Nat.le_succ_diag_r. Qed.

Lemma le_antisym : forall n m : nat, n <= m -> m <= n -> n = m.
Proof. lia. Qed.

Lemma le_trans : forall n m p : nat, n <= m -> m <= p -> n <= p.
Proof. exact Nat.le_trans. Qed.

Lemma le_lt_trans : forall n m p : nat, n <= m -> m < p -> n < p.
Proof. exact Nat.le_lt_trans. Qed.

Lemma le_lt_or_eq : forall n m : nat, n <= m -> n < m \/ n = m.
Proof. lia. Qed.

Lemma le_not_lt : forall n m : nat, n <= m -> ~ m < n.
Proof. lia. Qed.

Lemma le_or_lt : forall n m : nat, n <= m \/ m < n.
Proof. lia. Qed.

Lemma lt_O_Sn : forall n : nat, 0 < S n.
Proof. exact Nat.lt_0_succ. Qed.

Lemma lt_n_O : forall n : nat, ~ n < 0.
Proof. exact Nat.nlt_0_r. Qed.

Lemma lt_n_Sn : forall n : nat, n < S n.
Proof. exact Nat.lt_succ_diag_r. Qed.

Lemma lt_S : forall n m : nat, n < m -> n < S m.
Proof. lia. Qed.

Lemma lt_n_S : forall n m : nat, n < m -> S n < S m.
Proof. lia. Qed.

Lemma lt_irrefl : forall n : nat, ~ n < n.
Proof. exact Nat.lt_irrefl. Qed.

Lemma lt_trans : forall n m p : nat, n < m -> m < p -> n < p.
Proof. exact Nat.lt_trans. Qed.

Lemma lt_le_trans : forall n m p : nat, n < m -> m <= p -> n < p.
Proof. exact Nat.lt_le_trans. Qed.

Lemma lt_le_weak : forall n m : nat, n < m -> n <= m.
Proof. exact Nat.lt_le_incl. Qed.

Lemma lt_not_le : forall n m : nat, n < m -> ~ m <= n.
Proof. lia. Qed.

Lemma gt_Sn_O : forall n : nat, S n > 0.
Proof. lia. Qed.

Lemma gt_Sn_n : forall n : nat, S n > n.
Proof. lia. Qed.

Lemma gt_n_S : forall n m : nat, n > m -> S n > S m.
Proof. lia. Qed.

Lemma gt_trans : forall n m p : nat, n > m -> m > p -> n > p.
Proof. lia. Qed.

(** ** Predecessor *)

Lemma S_pred : forall n m : nat, m < n -> n = S (Nat.pred n).
Proof. lia. Qed.

Lemma lt_pred : forall n m : nat, S n < m -> n < Nat.pred m.
Proof. lia. Qed.

Lemma lt_pred_n_n : forall n : nat, 0 < n -> Nat.pred n < n.
Proof. lia. Qed.

Lemma gt_pred : forall n m : nat, m > S n -> Nat.pred m > n.
Proof. lia. Qed.

(** ** Addition *)

Lemma plus_comm : forall n m : nat, n + m = m + n.
Proof. exact Nat.add_comm. Qed.

Lemma plus_assoc_reverse : forall n m p : nat, n + m + p = n + (m + p).
Proof. symmetry; apply Nat.add_assoc. Qed.

Lemma plus_Snm_nSm : forall n m : nat, S n + m = n + S m.
Proof. exact Nat.add_succ_comm. Qed.

Lemma le_plus_trans : forall n m p : nat, n <= m -> n <= m + p.
Proof. lia. Qed.

Lemma lt_plus_trans : forall n m p : nat, n < m -> n < m + p.
Proof. lia. Qed.

Lemma plus_le_compat : forall n m p q : nat, n <= m -> p <= q -> n + p <= m + q.
Proof. lia. Qed.

Lemma plus_lt_compat_l : forall n m p : nat, n < m -> p + n < p + m.
Proof. lia. Qed.

Lemma plus_lt_compat_r : forall n m p : nat, n < m -> n + p < m + p.
Proof. lia. Qed.

(** ** Subtraction *)

Lemma minus_n_O : forall n : nat, n = n - 0.
Proof. symmetry; apply Nat.sub_0_r. Qed.

Lemma minus_plus : forall n m : nat, n + m - n = m.
Proof. lia. Qed.

(** ** Multiplication *)

Lemma mult_comm : forall n m : nat, n * m = m * n.
Proof. exact Nat.mul_comm. Qed.

Lemma mult_assoc : forall n m p : nat, n * (m * p) = n * m * p.
Proof. exact Nat.mul_assoc. Qed.

Lemma mult_assoc_reverse : forall n m p : nat, n * m * p = n * (m * p).
Proof. symmetry; apply Nat.mul_assoc. Qed.

Lemma mult_plus_distr_r : forall n m p : nat, (n + m) * p = n * p + m * p.
Proof. exact Nat.mul_add_distr_r. Qed.

Lemma mult_minus_distr_r : forall n m p : nat, (n - m) * p = n * p - m * p.
Proof. exact Nat.mul_sub_distr_r. Qed.
