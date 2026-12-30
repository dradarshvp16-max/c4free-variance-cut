import C4FreeVarianceCut.DefectSizeOne
import C4FreeVarianceCut.Independence
import Mathlib.Tactic

namespace C4FreeVarianceCut

section Order64

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem (Universal Non-Bipartiteness).** No $q$-regular $C_4$-free graph on $q^2$ vertices ($q \ge 2$) is bipartite. -/
theorem not_bipartite_of_q_sq (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (hq2 : 2 ≤ q) (hcard : Fintype.card V = q * q)
    (hreg : G.IsRegularOfDegree q) (hC4 : IsC4Free G)
    {X Y : Finset V} (hdisj : Disjoint X Y) (hunion : X ∪ Y = Finset.univ)
    (hX_indep : ∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b)
    (hY_indep : ∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b) : False := by
  have hd_X_in_X : ∀ x ∈ X, dS G X x = 0 := by
    intro x hx
    rw [dS, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
    exact hX_indep x hx u hu.2 hu.1
  have hd_X_in_Y : ∀ y ∈ Y, dS G X y = q := by
    intro y hy
    have hsub : G.neighborFinset y ⊆ X := by
      intro u hu
      have hu_univ : u ∈ X ∪ Y := hunion ▸ Finset.mem_univ u
      rcases Finset.mem_union.1 hu_univ with huX | huY
      · exact huX
      · exact False.elim (hY_indep y hy u huY ((SimpleGraph.mem_neighborFinset G y u).1 hu))
    rw [dS, Finset.inter_eq_left.2 hsub, SimpleGraph.card_neighborFinset_eq_degree, hreg y]
  have hsum : ∑ v : V, dS G X v = q * X.card := sum_dS_eq G hreg X
  have hsplit : ∑ v : V, dS G X v = ∑ x ∈ X, dS G X x + ∑ y ∈ Y, dS G X y := by
    conv_lhs => rw [← hunion, Finset.sum_union hdisj]
  rw [hsplit] at hsum
  rw [Finset.sum_eq_zero hd_X_in_X, zero_add,
    Finset.sum_congr rfl hd_X_in_Y, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  have hXY_eq : X.card = Y.card := by
    have hq_pos : 0 < q := by omega
    exact Nat.eq_of_mul_eq_mul_left hq_pos hsum.symm
  have htot : X.card + Y.card = q * q := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcard]
  have h2X : 2 * X.card = q * q := by omega
  have hX_ne : X.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h0
    rw [h0, Finset.card_empty, mul_zero] at h2X
    nlinarith
  have hind := (indep_bound G (by omega) hcard hreg hC4 hX_ne hX_indep).1
  have h2X_z : 2 * (X.card : ℤ) = (q : ℤ) ^ 2 := by
    have : 2 * X.card = q ^ 2 := by simpa [sq] using h2X
    exact_mod_cast this
  have hq2_z : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq2
  nlinarith

private lemma sum_dS_sub_eq_twice (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ v ∈ S, dS G S v = ((S ×ˢ S).filter fun p : V × V => G.Adj p.1 p.2).card := by
  have hset : (S ×ˢ S).filter (fun p : V × V => G.Adj p.1 p.2) =
      S.biUnion fun v => (G.neighborFinset v ∩ S).map
        ⟨fun u => (v, u), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨v, u⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_map, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨⟨hv, hu⟩, hvu⟩
      exact ⟨v, hv, u, ⟨hvu, hu⟩, rfl⟩
    · rintro ⟨v', hv', u', ⟨hv'u', hu'⟩, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨⟨hv', hu'⟩, hv'u'⟩
  have hdisj : (S : Set V).PairwiseDisjoint fun v =>
      (G.neighborFinset v ∩ S).map ⟨fun u => (v, u), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    intro v₁ _ v₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ ha hb
    simp only [Finset.mem_map] at ha hb
    rcases ha with ⟨_, _, h1'⟩
    rcases hb with ⟨_, _, h2'⟩
    exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
  rw [hset, Finset.card_biUnion hdisj]
  simp only [Finset.card_map, dS]

/-- **Theorem ($32 \sqcup 32$ Balanced Cut Bound at $n = 64$).** Every $32$-subset $S$ satisfies $70 \le 2 e_G(S) \le 186$ (i.e. $35 \le e_G(S) \le 93$). -/
theorem cut_balance_32_32 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 64) (hreg : G.IsRegularOfDegree 8) (hC4 : IsC4Free G)
    {S : Finset V} (hS : S.card = 32) :
    let twiceEG := ((S ×ˢ S).filter fun p : V × V => G.Adj p.1 p.2).card
    70 ≤ twiceEG ∧ twiceEG ≤ 186 := by
  intro twiceEG
  let H := missingPairGraph G
  have hregH : H.IsRegularOfDegree 7 :=
    missingPairGraph_isRegular (by decide) hcard hreg hC4
  have hsum_tot : ∑ v : V, (dS G S v : ℤ) = 256 := by
    have := sum_dS_eq G hreg S
    rw [hS] at this
    exact_mod_cast this
  have hsum_in : ∑ v ∈ S, (dS G S v : ℤ) = (twiceEG : ℤ) := by
    exact_mod_cast sum_dS_sub_eq_twice G S
  have hdisj : Disjoint S (Finset.univ \ S) := disjoint_sdiff_self_right
  have hunion : S ∪ (Finset.univ \ S) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ S)
  have hsum_out : ∑ w ∈ Finset.univ \ S, (dS G S w : ℤ) = 256 - (twiceEG : ℤ) := by
    have hsplit : ∑ v : V, (dS G S v : ℤ) =
        ∑ v ∈ S, (dS G S v : ℤ) + ∑ w ∈ Finset.univ \ S, (dS G S w : ℤ) := by
      conv_lhs => rw [← hunion, Finset.sum_union hdisj]
    linarith
  have hcard_out : (Finset.univ \ S).card = 32 := by
    have := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, hcard, hS] at this
    omega
  have hcs_in := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℤ)) (fun v => (dS G S v : ℤ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hS] at hcs_in
  rw [hsum_in] at hcs_in
  have hcs_out := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ \ S)
    (fun _ => (1 : ℤ)) (fun w => (dS G S w : ℤ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_out] at hcs_out
  rw [hsum_out] at hcs_out
  have hvar := variance_cut_int G (by decide) hcard hreg hC4 S
  rw [hS] at hvar
  norm_num at hvar
  have hexp : ∀ v : V, ((8 : ℤ) * (dS G S v : ℤ) - 32) ^ 2 =
      64 * (dS G S v : ℤ) ^ 2 - 512 * (dS G S v : ℤ) + 1024 := by
    intro v; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at hvar
  rw [hsum_tot] at hvar
  have hsum_sq_tot : ∑ v : V, (dS G S v : ℤ) ^ 2 = 1024 + (eHCut H S : ℤ) := by
    norm_num at hvar
    linarith
  have hsum_sq_split : ∑ v : V, (dS G S v : ℤ) ^ 2 =
      ∑ v ∈ S, (dS G S v : ℤ) ^ 2 + ∑ w ∈ Finset.univ \ S, (dS G S w : ℤ) ^ 2 := by
    conv_lhs => rw [← hunion, Finset.sum_union hdisj]
  have hecut_le : (eHCut H S : ℤ) ≤ 224 := by
    have h := twiceEHIn_add_eHCut H hregH S
    rw [hS] at h
    have h_le : eHCut H S ≤ 7 * 32 := by omega
    exact_mod_cast h_le
  norm_num at hcs_in hcs_out
  have hquad : (twiceEG : ℤ) ^ 2 + (256 - (twiceEG : ℤ)) ^ 2 ≤ 32 * (1024 + 224) := by
    nlinarith
  have heven : Even twiceEG := even_card_adj_filter G S
  have hbounds_z : 69 ≤ (twiceEG : ℤ) ∧ (twiceEG : ℤ) ≤ 187 := by
    constructor <;> nlinarith
  rcases heven with ⟨k, hk⟩
  omega

/-- **Theorem (Bipartite Defect Component Floor $c \ge 2$ at $n = 64$).** -/
theorem bipartite_defect_c_ge_2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 64) (hreg : G.IsRegularOfDegree 8) (hC4 : IsC4Free G)
    {X Y : Finset V} (hdisj : Disjoint X Y) (hX_ne : X.Nonempty) (hXY_card : X.card = Y.card)
    (hX_to_Y : ∀ u ∈ X, ∀ v : V, (missingPairGraph G).Adj u v → v ∈ Y)
    (hY_to_X : ∀ u ∈ Y, ∀ v : V, (missingPairGraph G).Adj u v → v ∈ X) :
    16 ≤ (X ∪ Y).card := by
  let H := missingPairGraph G
  let C := X ∪ Y
  have hC_closed : ∀ u ∈ C, ∀ v : V, H.Adj u v → v ∈ C := by
    intro u hu v huv
    rcases Finset.mem_union.1 hu with huX | huY
    · exact Finset.mem_union.2 (Or.inr (hX_to_Y u huX v huv))
    · exact Finset.mem_union.2 (Or.inl (hY_to_X u huY v huv))
  have hquant := component_quantization G (by decide) hcard hreg hC4 hC_closed
  have hC_card : C.card = X.card + Y.card := Finset.card_union_of_disjoint hdisj
  let c : ℕ := C.card / 8
  have hC_eq : C.card = 8 * c := by
    have := Nat.div_add_mod C.card 8
    omega
  have hc_pos : 1 ≤ c := by
    have hpos : 0 < C.card := by
      have := Finset.card_pos.2 hX_ne
      omega
    omega
  have hX_eq : X.card = 4 * c := by omega
  have hregH : H.IsRegularOfDegree 7 :=
    missingPairGraph_isRegular (by decide) hcard hreg hC4
  have htwice0 : twiceEHIn H X = 0 := by
    unfold twiceEHIn
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨u, v⟩ hp huv
    simp only [Finset.mem_product] at hp
    have hvY := hX_to_Y u hp.1 v huv
    exact (Finset.disjoint_left.1 hdisj) hp.2 hvY
  have hcutX : eHCut H X = 28 * c := by
    have h := twiceEHIn_add_eHCut H hregH X
    rw [htwice0, zero_add, hX_eq] at h
    omega
  have hvar := variance_cut_int G (by decide) hcard hreg hC4 X
  rw [hX_eq, hcutX] at hvar
  norm_num at hvar
  have hdC : ∀ v : V, dS G X v + dS G Y v = c := by
    intro v
    have hdv : dS G C v = c := hquant.2 v
    have hd_split : dS G C v = dS G X v + dS G Y v := by
      dsimp only [dS, C]
      rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
      exact hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    omega
  have hpt : ∀ v : V, ((8 : ℤ) * (dS G X v : ℤ) - 4 * (c : ℤ)) ^ 2 ≤ 16 * (c : ℤ) ^ 2 := by
    intro v
    have hle : dS G X v ≤ c := by have := hdC v; omega
    have hle_z : (dS G X v : ℤ) ≤ (c : ℤ) := by exact_mod_cast hle
    have hge_z : (0 : ℤ) ≤ (dS G X v : ℤ) := Int.natCast_nonneg _
    have hdiff : |(2 : ℤ) * (dS G X v : ℤ) - (c : ℤ)| ≤ (c : ℤ) := abs_le.2 ⟨by linarith, by linarith⟩
    have hsq : ((2 : ℤ) * (dS G X v : ℤ) - (c : ℤ)) ^ 2 ≤ (c : ℤ) ^ 2 := by
      nlinarith [sq_abs ((2 : ℤ) * (dS G X v : ℤ) - (c : ℤ))]
    have hid : ((8 : ℤ) * (dS G X v : ℤ) - 4 * (c : ℤ)) ^ 2 =
        16 * ((2 : ℤ) * (dS G X v : ℤ) - (c : ℤ)) ^ 2 := by push_cast; ring
    nlinarith
  have hsum_ub := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt v
  rw [hvar, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at hsum_ub
  push_cast at hsum_ub
  have hc_z : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc_pos
  have hc2 : (2 : ℤ) ≤ (c : ℤ) := by nlinarith
  have hc2_nat : 2 ≤ c := by exact_mod_cast hc2
  change 16 ≤ C.card
  omega

end Order64

end C4FreeVarianceCut
