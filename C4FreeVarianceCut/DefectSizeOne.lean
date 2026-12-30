import C4FreeVarianceCut.VarianceCut
import Mathlib.Tactic

namespace C4FreeVarianceCut

section DefectSizeOne

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma even_card_adj_filter (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Even ((S ×ˢ S).filter fun p : V × V => G.Adj p.1 p.2).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    let P := (insert a S ×ˢ insert a S).filter fun p : V × V => G.Adj p.1 p.2
    let P₀ := (S ×ˢ S).filter fun p : V × V => G.Adj p.1 p.2
    let P₁ := S.filter fun y => G.Adj a y
    let P₂ := S.filter fun x => G.Adj x a
    let f₁ : V → V × V := fun y => (a, y)
    let f₂ : V → V × V := fun x => (x, a)
    have hsplit : P = P₀ ∪ (P₁.image f₁ ∪ P₂.image f₂) := by
      ext ⟨x, y⟩
      simp only [P, P₀, P₁, P₂, f₁, f₂, Finset.mem_union, Finset.mem_filter,
        Finset.mem_product, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro ⟨⟨rfl | hx, rfl | hy⟩, hadj⟩
        · exact False.elim (G.loopless.irrefl _ hadj)
        · exact Or.inr (Or.inl ⟨y, ⟨hy, hadj⟩, rfl⟩)
        · exact Or.inr (Or.inr ⟨x, ⟨hx, hadj⟩, rfl⟩)
        · exact Or.inl ⟨⟨hx, hy⟩, hadj⟩
      · rintro (⟨⟨hx, hy⟩, hadj⟩ | (⟨y', ⟨hy', hadj⟩, hpair⟩ | ⟨x', ⟨hx', hadj⟩, hpair⟩))
        · exact ⟨⟨Or.inr hx, Or.inr hy⟩, hadj⟩
        · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          exact ⟨⟨Or.inl rfl, Or.inr hy'⟩, hadj⟩
        · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          exact ⟨⟨Or.inr hx', Or.inl rfl⟩, hadj⟩
    have hd0 : Disjoint P₀ (P₁.image f₁ ∪ P₂.image f₂) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h0 h12
      simp only [P₀, Finset.mem_filter, Finset.mem_product] at h0
      rcases Finset.mem_union.1 h12 with h1 | h2
      · simp only [P₁, f₁, Finset.mem_image] at h1
        rcases h1 with ⟨_, _, hpair⟩
        exact ha ((Prod.mk.inj hpair).1 ▸ h0.1.1)
      · simp only [P₂, f₂, Finset.mem_image] at h2
        rcases h2 with ⟨_, _, hpair⟩
        exact ha ((Prod.mk.inj hpair).2 ▸ h0.1.2)
    have hd12 : Disjoint (P₁.image f₁) (P₂.image f₂) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [P₁, f₁, Finset.mem_image, Finset.mem_filter] at h1
      simp only [P₂, f₂, Finset.mem_image, Finset.mem_filter] at h2
      rcases h1 with ⟨_, _, hp1⟩
      rcases h2 with ⟨x', hx', hp2⟩
      have hax : a = x' := (Prod.mk.inj hp1).1.trans (Prod.mk.inj hp2).1.symm
      exact ha (hax ▸ hx'.1)
    have hinj1 : Function.Injective f₁ := fun _ _ h => (Prod.mk.inj h).2
    have hinj2 : Function.Injective f₂ := fun _ _ h => (Prod.mk.inj h).1
    have hP12 : P₁.card = P₂.card := by
      congr 1; ext x; simp [P₁, P₂, G.adj_comm]
    change Even P.card
    rw [hsplit, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd12,
      Finset.card_image_of_injective P₁ hinj1, Finset.card_image_of_injective P₂ hinj2, hP12]
    change Even P₀.card at ih
    rcases ih with ⟨k, hk⟩
    rw [hk]
    exact ⟨k + P₂.card, by omega⟩

/-- **Theorem (Universal Size-$q$ Defect Elimination).** For any even $q \ge 4$, no $q$-regular $C_4$-free graph on $q^2$ vertices can have a size-$q$ component in $H$. -/
theorem no_size_q_component (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (hq4 : 4 ≤ q) (hq_even : Even q) (hcard : Fintype.card V = q * q)
    (hreg : G.IsRegularOfDegree q) (hC4 : IsC4Free G) {C : Finset V}
    (hC_card : C.card = q)
    (hC_closed : ∀ u ∈ C, ∀ v : V, (missingPairGraph G).Adj u v → v ∈ C) :
    False := by
  have hq : 1 ≤ q := by omega
  have hquant := component_quantization G hq hcard hreg hC4 hC_closed
  have hdC : ∀ v : V, dS G C v = 1 := by
    intro v
    rw [hquant.2 v, hC_card, Nat.div_self hq]
  have huniq : ∀ v : V, ∃! y, y ∈ C ∧ G.Adj v y := by
    intro v
    have hcard1 : (G.neighborFinset v ∩ C).card = 1 := hdC v
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hcard1
    refine ⟨y, ?_, ?_⟩
    · have hmem : y ∈ G.neighborFinset v ∩ C := by rw [hy]; simp
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hmem
      exact ⟨hmem.2, hmem.1⟩
    · intro y' ⟨hy'C, hvy'⟩
      have hmem : y' ∈ G.neighborFinset v ∩ C := by
        simp [SimpleGraph.mem_neighborFinset, hvy', hy'C]
      rw [hy, Finset.mem_singleton] at hmem
      exact hmem
  choose mate hmate_prop hmate_uniq using huniq
  have hmate_invol : ∀ z ∈ C, mate (mate z) = z := by
    intro z hz
    have h1 := hmate_prop z
    exact (hmate_uniq (mate z) z ⟨hz, (G.adj_comm _ _).1 h1.2⟩).symm
  let U : V → Finset V := fun z => (G.neighborFinset z).erase (mate z)
  have hU_sub : ∀ z ∈ C, U z ⊆ Finset.univ \ C := by
    intro z _ w hw
    simp only [U, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hwC
    exact hw.1 (hmate_uniq z w ⟨hwC, hw.2⟩)
  have hU_card : ∀ z ∈ C, (U z).card = q - 1 := by
    intro z hz
    have hmem : mate z ∈ G.neighborFinset z := by
      simp [SimpleGraph.mem_neighborFinset, (hmate_prop z).2]
    rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree, hreg z]
  have hU_disj : (C : Set V).PairwiseDisjoint U := by
    intro z₁ hz₁ z₂ hz₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [U, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw1 hw2
    have hm1 := hmate_uniq w z₁ ⟨hz₁, (G.adj_comm _ _).1 hw1.2⟩
    have hm2 := hmate_uniq w z₂ ⟨hz₂, (G.adj_comm _ _).1 hw2.2⟩
    exact hne (hm1.trans hm2.symm)
  have hcard_sdiff : (Finset.univ \ C).card = (Finset.univ : Finset V).card - C.card := by
    have hdisj : Disjoint C (Finset.univ \ C) := disjoint_sdiff_self_right
    have hunion : C ∪ (Finset.univ \ C) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ C)
    have hcu := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj] at hcu
    omega
  have hU_union : C.biUnion U = Finset.univ \ C := by
    apply Finset.eq_of_subset_of_card_le
    · rw [Finset.biUnion_subset]
      exact hU_sub
    · rw [Finset.card_biUnion hU_disj]
      have hterm : ∀ z ∈ C, (U z).card = q - 1 := hU_card
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hC_card,
        hcard_sdiff, Finset.card_univ, hcard, hC_card]
      rcases q with _ | q'
      · omega
      · have hmul : (q' + 1) * (q' + 1) = (q' + 1) * q' + (q' + 1) := by ring
        rw [hmul, Nat.add_sub_cancel, Nat.add_sub_cancel]
  obtain ⟨z, hz⟩ := Finset.card_pos.1 (by omega : 0 < C.card)
  have hUz_reg1 : ∀ w ∈ U z, (G.neighborFinset w ∩ U z).card = 1 := by
    intro w hw
    have hw_not_C : w ∉ C := (Finset.mem_sdiff.1 (hU_sub z hz hw)).2
    have hw_adj_z : G.Adj w z := by
      simp only [U, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
      exact (G.adj_comm _ _).1 hw.2
    have hmate_w : mate w = z := (hmate_uniq w z ⟨hz, hw_adj_z⟩).symm
    have h_zero_mate : (G.neighborFinset w ∩ U (mate z)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      have hu_U : u ∈ U (mate z) := (Finset.mem_inter.1 hu).2
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, U, Finset.mem_erase] at hu
      have hwy : w ≠ mate z := fun heq => hw_not_C (heq ▸ (hmate_prop z).1)
      have huz : u ≠ z := by
        intro heq; subst heq
        exact (Finset.mem_sdiff.1 (hU_sub (mate u) (hmate_prop u).1 hu_U)).2 hz
      exact hC4 w z (mate z) u hwy huz.symm hw_adj_z (hmate_prop z).2
        hu.2.2 ((G.adj_comm _ _).1 hu.1)
    have h_one_other : ∀ z' ∈ C, z' ≠ z → z' ≠ mate z →
        (G.neighborFinset w ∩ U z').card = 1 := by
      intro z' hz' hnz hnm
      have hnotH : ¬ (missingPairGraph G).Adj w z' := fun hH =>
        hw_not_C (hC_closed z' hz' w (((missingPairGraph G).adj_comm _ _).1 hH))
      have hwz' : w ≠ z' := fun heq => hw_not_C (heq ▸ hz')
      have hpos : 0 < (G.neighborFinset w ∩ G.neighborFinset z').card := by
        by_contra h0
        have h0' : (G.neighborFinset w ∩ G.neighborFinset z').card = 0 := by omega
        exact hnotH ⟨hwz', h0'⟩
      have hle := c4Free_commonNeighbors_card_le_one hC4 hwz'
      have hcard1 : (G.neighborFinset w ∩ G.neighborFinset z').card = 1 := by omega
      obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hcard1
      have hu_mem : u ∈ G.neighborFinset w ∩ G.neighborFinset z' := by rw [hu]; simp
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu_mem
      have hu_ne : u ≠ mate z' := by
        intro heq
        have hu_in_C : u ∈ C := heq ▸ (hmate_prop z').1
        have hz_eq : u = z := (hmate_uniq w u ⟨hu_in_C, hu_mem.1⟩).trans hmate_w
        have hm_eq : mate z' = z := heq.symm.trans hz_eq
        have hz'_eq : z' = mate z := by rw [← hmate_invol z' hz', hm_eq]
        exact hnm hz'_eq
      have hu_U : u ∈ G.neighborFinset w ∩ U z' := by
        simp [U, Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
          hu_mem.1, hu_mem.2, hu_ne]
      have hsub : G.neighborFinset w ∩ U z' ⊆ G.neighborFinset w ∩ G.neighborFinset z' := by
        intro x hx
        simp only [Finset.mem_inter, U, Finset.mem_erase] at hx ⊢
        exact ⟨hx.1, hx.2.2⟩
      have hle' : (G.neighborFinset w ∩ U z').card ≤ 1 :=
        (Finset.card_le_card hsub).trans hle
      have hpos' : 0 < (G.neighborFinset w ∩ U z').card := Finset.card_pos.2 ⟨u, hu_U⟩
      omega
    have hsplit_w : G.neighborFinset w =
        (G.neighborFinset w ∩ C) ∪ C.biUnion (fun z' => G.neighborFinset w ∩ U z') := by
      ext u
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion]
      constructor
      · intro hu
        by_cases huC : u ∈ C
        · exact Or.inl ⟨hu, huC⟩
        · have hu_diff : u ∈ Finset.univ \ C := by simp [huC]
          rw [← hU_union, Finset.mem_biUnion] at hu_diff
          rcases hu_diff with ⟨z', hz', huU⟩
          exact Or.inr ⟨z', hz', hu, huU⟩
      · rintro (⟨hu, _⟩ | ⟨z', _, hu, _⟩) <;> exact hu
    have hdisj_CU : Disjoint (G.neighborFinset w ∩ C)
        (C.biUnion fun z' => G.neighborFinset w ∩ U z') := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_inter, Finset.mem_biUnion] at hu1 hu2
      rcases hu2 with ⟨z', hz', _, huU⟩
      exact (Finset.mem_sdiff.1 (hU_sub z' hz' huU)).2 hu1.2
    have hdisj_Us : (C : Set V).PairwiseDisjoint (fun z' => G.neighborFinset w ∩ U z') := by
      intro z₁ hz₁ z₂ hz₂ hne
      dsimp only [Function.onFun]
      exact (hU_disj hz₁ hz₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hdeg_sum := congrArg Finset.card hsplit_w
    have hd_w : (G.neighborFinset w ∩ C).card = 1 := hdC w
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg w,
      Finset.card_union_of_disjoint hdisj_CU, Finset.card_biUnion hdisj_Us, hd_w] at hdeg_sum
    let C₀ := (C.erase z).erase (mate z)
    have hm_ne_z : mate z ≠ z := by
      intro h
      have hadj := (hmate_prop z).2
      rw [h] at hadj
      exact G.loopless.irrefl z hadj
    have hC_split : C = insert z (insert (mate z) C₀) := by
      ext x
      simp only [C₀, Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro hx
        by_cases hxz : x = z
        · exact Or.inl hxz
        · by_cases hxm : x = mate z
          · exact Or.inr (Or.inl hxm)
          · exact Or.inr (Or.inr ⟨hxm, hxz, hx⟩)
      · rintro (rfl | rfl | ⟨_, _, hx⟩)
        · exact hz
        · exact (hmate_prop z).1
        · exact hx
    have hz_not : z ∉ insert (mate z) C₀ := by
      simp [C₀, hm_ne_z.symm]
    have hm_not : mate z ∉ C₀ := by
      simp [C₀]
    have hC₀_card : C₀.card = q - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hm_ne_z, (hmate_prop z).1⟩),
        Finset.card_erase_of_mem hz, hC_card]
      omega
    rw [hC_split, Finset.sum_insert hz_not, Finset.sum_insert hm_not, h_zero_mate] at hdeg_sum
    have hsum_C₀ : ∑ z' ∈ C₀, (G.neighborFinset w ∩ U z').card = q - 2 := by
      have hterm : ∀ z' ∈ C₀, (G.neighborFinset w ∩ U z').card = 1 := by
        intro z' hz'
        simp only [C₀, Finset.mem_erase] at hz'
        exact h_one_other z' hz'.2.2 hz'.2.1 hz'.1
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hC₀_card, mul_one]
    rw [hsum_C₀] at hdeg_sum
    omega
  have hsum_one : ∑ w ∈ U z, (G.neighborFinset w ∩ U z).card = q - 1 := by
    rw [Finset.sum_congr rfl hUz_reg1, Finset.sum_const, smul_eq_mul, hU_card z hz, mul_one]
  have hsum_eq_filter : ∑ w ∈ U z, (G.neighborFinset w ∩ U z).card =
      ((U z ×ˢ U z).filter fun p : V × V => G.Adj p.1 p.2).card := by
    have hset : (U z ×ˢ U z).filter (fun p : V × V => G.Adj p.1 p.2) =
        (U z).biUnion fun w => (G.neighborFinset w ∩ U z).map
          ⟨fun u => (w, u), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨w, u⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_map, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨⟨hw, hu⟩, hwu⟩
        exact ⟨w, hw, u, ⟨hwu, hu⟩, rfl⟩
      · rintro ⟨w', hw', u', ⟨hw'u', hu'⟩, hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact ⟨⟨hw', hu'⟩, hw'u'⟩
    have hdisj : ((U z : Set V)).PairwiseDisjoint fun w =>
        (G.neighborFinset w ∩ U z).map ⟨fun u => (w, u), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      intro w₁ _ w₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ ha hb
      simp only [Finset.mem_map] at ha hb
      rcases ha with ⟨_, _, h1'⟩
      rcases hb with ⟨_, _, h2'⟩
      exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
    rw [hset, Finset.card_biUnion hdisj]
    simp only [Finset.card_map]
  have heven := even_card_adj_filter G (U z)
  rw [← hsum_eq_filter, hsum_one] at heven
  rcases hq_even with ⟨k, hk⟩
  rcases heven with ⟨m, hm⟩
  omega

end DefectSizeOne

end C4FreeVarianceCut
