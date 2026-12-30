import C4FreeVarianceCut.VarianceCut
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace C4FreeVarianceCut

section Independence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem (Sharp Pair-Packing Independence Bound).** -/
theorem indep_bound (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (hq : 1 ≤ q) (hcard : Fintype.card V = q * q)
    (hreg : G.IsRegularOfDegree q) (hC4 : IsC4Free G)
    {I : Finset V} (hI_ne : I.Nonempty)
    (hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    (I.card : ℤ) ^ 2 + ((q : ℤ) - 1) * (I.card : ℤ) ≤
      (q : ℤ) ^ 2 * ((q : ℤ) - 1) ∧
    (I.card : ℤ) * ((I.card : ℤ) ^ 2 + ((q : ℤ) - 1) * (I.card : ℤ)) ≤
      (q : ℤ) ^ 2 * ((q : ℤ) - 1) * (I.card : ℤ) -
        ((q : ℤ) ^ 2 - (I.card : ℤ)) * (twiceEHIn (missingPairGraph G) I : ℤ) := by
  let H := missingPairGraph G
  have hregH : H.IsRegularOfDegree (q - 1) :=
    missingPairGraph_isRegular hq hcard hreg hC4
  have hd_zero : ∀ v ∈ I, dS G I v = 0 := by
    intro v hv
    rw [dS, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
    exact hI_indep v hv u hu.2 hu.1
  have hsum_out : ∑ w ∈ Finset.univ \ I, (dS G I w : ℤ) = (q : ℤ) * (I.card : ℤ) := by
    have hsplit : ∑ v : V, (dS G I v : ℤ) =
        ∑ v ∈ I, (dS G I v : ℤ) + ∑ w ∈ Finset.univ \ I, (dS G I w : ℤ) := by
      have hdisj : Disjoint I (Finset.univ \ I) := disjoint_sdiff_self_right
      have hunion : I ∪ (Finset.univ \ I) = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ I)
      conv_lhs => rw [← hunion, Finset.sum_union hdisj]
    have hzero : ∑ v ∈ I, (dS G I v : ℤ) = 0 :=
      Finset.sum_eq_zero fun v hv => by simp [hd_zero v hv]
    have htot : ∑ v : V, (dS G I v : ℤ) = (q : ℤ) * (I.card : ℤ) := by
      exact_mod_cast sum_dS_eq G hreg I
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ \ I)
    (fun _ => (1 : ℤ)) (fun w => (dS G I w : ℤ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hsum_out] at hcs
  have hcard_sdiff : (Finset.univ \ I).card = (Finset.univ : Finset V).card - I.card := by
    have hdisj : Disjoint I (Finset.univ \ I) := disjoint_sdiff_self_right
    have hunion : I ∪ (Finset.univ \ I) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ I)
    have hcu := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj] at hcu
    omega
  have hcard_out : ((Finset.univ \ I).card : ℤ) = (q : ℤ) ^ 2 - (I.card : ℤ) := by
    rw [hcard_sdiff, Finset.card_univ, hcard]
    have hle : I.card ≤ q * q := by simpa [hcard] using Finset.card_le_univ I
    zify [hle]
    ring
  rw [hcard_out] at hcs
  have hcut : (twiceEHIn H I : ℤ) + (eHCut H I : ℤ) = ((q : ℤ) - 1) * (I.card : ℤ) := by
    have := congrArg (Nat.cast (R := ℤ)) (twiceEHIn_add_eHCut H hregH I)
    push_cast [hq] at this
    exact this
  have hs_le : (I.card : ℤ) ≤ (q : ℤ) ^ 2 := by
    have hle : I.card ≤ q ^ 2 := by simpa [hcard, sq] using Finset.card_le_univ I
    exact_mod_cast hle
  have hsum_sq_eq : ∑ v : V, (dS G I v : ℤ) ^ 2 =
      ∑ w ∈ Finset.univ \ I, (dS G I w : ℤ) ^ 2 := by
    have hdisj : Disjoint I (Finset.univ \ I) := disjoint_sdiff_self_right
    have hunion : I ∪ (Finset.univ \ I) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ I)
    conv_lhs => rw [← hunion, Finset.sum_union hdisj]
    have hz : ∑ v ∈ I, (dS G I v : ℤ) ^ 2 = 0 :=
      Finset.sum_eq_zero fun v hv => by simp [hd_zero v hv]
    omega
  have hsum_sq_val : ∑ v : V, (dS G I v : ℤ) ^ 2 =
      (I.card : ℤ) ^ 2 + (eHCut H I : ℤ) := by
    have hnat := sum_dS_mul_pred G hC4 I
    have htwice_le : twiceEHIn H I ≤ I.card * (I.card - 1) := by
      unfold twiceEHIn
      rw [card_mul_pred_eq_offDiag I]
      refine Finset.card_le_card fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨hp.1, hp.2.1⟩
    have hnat2 : ∑ v : V, dS G I v * dS G I v =
        ∑ v : V, (dS G I v * (dS G I v - 1) + dS G I v) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rcases Nat.eq_zero_or_pos (dS G I v) with h0 | hpos
      · simp [h0]
      · zify [hpos]; ring
    rw [Finset.sum_add_distrib, hnat, sum_dS_eq G hreg I] at hnat2
    have hnat_z : (∑ v : V, (dS G I v : ℤ) ^ 2) =
        ((I.card * (I.card - 1) - twiceEHIn H I : ℕ) : ℤ) + (q * I.card : ℤ) := by
      have : (∑ v : V, (dS G I v : ℤ) ^ 2) = ((∑ v : V, dS G I v * dS G I v : ℕ) : ℤ) := by
        push_cast; refine Finset.sum_congr rfl fun v _ => by ring
      rw [this, hnat2]; push_cast; rfl
    rw [hnat_z]
    have htwice_z : ((I.card * (I.card - 1) - twiceEHIn H I : ℕ) : ℤ) =
        (I.card : ℤ) * ((I.card : ℤ) - 1) - (twiceEHIn H I : ℤ) := by
      have hs1 : 1 ≤ I.card := Finset.card_pos.2 hI_ne
      zify [htwice_le, hs1]
    rw [htwice_z]
    linarith
  rw [← hsum_sq_eq, hsum_sq_val] at hcs
  have hmain2 : (I.card : ℤ) * ((I.card : ℤ) ^ 2 + ((q : ℤ) - 1) * (I.card : ℤ)) ≤
      (q : ℤ) ^ 2 * ((q : ℤ) - 1) * (I.card : ℤ) -
        ((q : ℤ) ^ 2 - (I.card : ℤ)) * (twiceEHIn H I : ℤ) := by
    have heh : (eHCut H I : ℤ) = ((q : ℤ) - 1) * (I.card : ℤ) - (twiceEHIn H I : ℤ) := by linarith
    rw [heh] at hcs
    nlinarith
  have hmain1 : (I.card : ℤ) ^ 2 + ((q : ℤ) - 1) * (I.card : ℤ) ≤
      (q : ℤ) ^ 2 * ((q : ℤ) - 1) := by
    have hnonneg : 0 ≤ ((q : ℤ) ^ 2 - (I.card : ℤ)) * (twiceEHIn H I : ℤ) :=
      mul_nonneg (sub_nonneg.2 hs_le) (Int.natCast_nonneg _)
    nlinarith
  exact ⟨hmain1, hmain2⟩

lemma alpha_le_5_of_q4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 16) (hreg : G.IsRegularOfDegree 4) (hC4 : IsC4Free G)
    {I : Finset V} (hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    I.card ≤ 5 := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  · have h := (indep_bound G (by decide) hcard hreg hC4 hne hI_indep).1
    by_contra hgt
    norm_num at h
    have h6 : (6 : ℤ) ≤ (I.card : ℤ) := by omega
    nlinarith

lemma alpha_le_17_of_q8 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 64) (hreg : G.IsRegularOfDegree 8) (hC4 : IsC4Free G)
    {I : Finset V} (hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    I.card ≤ 17 := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  · have h := (indep_bound G (by decide) hcard hreg hC4 hne hI_indep).1
    by_contra hgt
    norm_num at h
    have h18 : (18 : ℤ) ≤ (I.card : ℤ) := by omega
    nlinarith

/-- **Theorem (Neighborhood Independence & Triangle–Defect Coupling).** -/
lemma neighborFinset_indep_in_H (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ∀ x ∈ G.neighborFinset v, ∀ y ∈ G.neighborFinset v,
      ¬ (missingPairGraph G).Adj x y := by
  intro x hx y hy hH
  simp only [SimpleGraph.mem_neighborFinset] at hx hy
  exact not_missingPair_of_commonNeighbor ((G.adj_comm _ _).1 hx) ((G.adj_comm _ _).1 hy) hH

lemma neighborFinset_zero_into_H_neighbor (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : ∀ u ∈ G.neighborFinset v, dS G ((missingPairGraph G).neighborFinset v) u = 0 := by
  intro u hu
  rw [dS, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu hw
  exact not_missingPair_of_commonNeighbor hu ((G.adj_comm _ _).1 hw.1) hw.2

end Independence

end C4FreeVarianceCut
