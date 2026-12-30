import C4FreeVarianceCut.Basic
import Mathlib.Tactic

namespace C4FreeVarianceCut

section VarianceCut

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of $G$-neighbors of $v$ lying in $S$. -/
def dS (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℕ :=
  (G.neighborFinset v ∩ S).card

/-- Twice the number of $H$-edges inside $S$. -/
def twiceEHIn (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) : ℕ :=
  ((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card

/-- Number of $H$-edges crossing the cut $(S, V \setminus S)$. -/
def eHCut (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) : ℕ :=
  ((S ×ˢ (Finset.univ \ S)).filter fun p => H.Adj p.1 p.2).card

lemma sum_dS_eq (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (hreg : G.IsRegularOfDegree q) (S : Finset V) :
    ∑ v : V, dS G S v = q * S.card := by
  have hrewrite : ∀ v : V, dS G S v = ∑ x ∈ S, if G.Adj v x then 1 else 0 := by
    intro v
    rw [dS, Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [SimpleGraph.mem_neighborFinset]
  simp_rw [hrewrite]
  rw [Finset.sum_comm]
  have hrow : ∀ x ∈ S, (∑ v : V, if G.Adj v x then 1 else 0) = q := by
    intro x _
    rw [← Finset.card_filter]
    have hset : (Finset.univ.filter fun v : V => G.Adj v x) = G.neighborFinset x := by
      ext v
      simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
    rw [hset, SimpleGraph.card_neighborFinset_eq_degree, hreg x]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, mul_comm]

lemma twiceEHIn_add_eHCut (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ}
    (hregH : H.IsRegularOfDegree d) (S : Finset V) :
    twiceEHIn H S + eHCut H S = d * S.card := by
  have h1 : twiceEHIn H S = ∑ x ∈ S, (H.neighborFinset x ∩ S).card := by
    unfold twiceEHIn
    have hset : (S ×ˢ S).filter (fun p : V × V => H.Adj p.1 p.2) =
        S.biUnion fun x => (H.neighborFinset x ∩ S).map
          ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_map, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨⟨hx, hy⟩, hxy⟩
        exact ⟨x, hx, y, ⟨hxy, hy⟩, rfl⟩
      · rintro ⟨x', hx', y', ⟨hx'y', hy'⟩, hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact ⟨⟨hx', hy'⟩, hx'y'⟩
    have hdisj : (S : Set V).PairwiseDisjoint fun x => (H.neighborFinset x ∩ S).map
        ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ ha hb
      simp only [Finset.mem_map] at ha hb
      rcases ha with ⟨_, _, h1'⟩
      rcases hb with ⟨_, _, h2'⟩
      exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
    rw [hset, Finset.card_biUnion hdisj]
    simp only [Finset.card_map]
  have h2 : eHCut H S = ∑ x ∈ S, (H.neighborFinset x ∩ (Finset.univ \ S)).card := by
    unfold eHCut
    have hset : (S ×ˢ (Finset.univ \ S)).filter (fun p : V × V => H.Adj p.1 p.2) =
        S.biUnion fun x => (H.neighborFinset x ∩ (Finset.univ \ S)).map
          ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_map, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨⟨hx, hy⟩, hxy⟩
        exact ⟨x, hx, y, ⟨hxy, hy⟩, rfl⟩
      · rintro ⟨x', hx', y', ⟨hx'y', hy'⟩, hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact ⟨⟨hx', hy'⟩, hx'y'⟩
    have hdisj : (S : Set V).PairwiseDisjoint fun x =>
        (H.neighborFinset x ∩ (Finset.univ \ S)).map
          ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ ha hb
      simp only [Finset.mem_map] at ha hb
      rcases ha with ⟨_, _, h1'⟩
      rcases hb with ⟨_, _, h2'⟩
      exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
    rw [hset, Finset.card_biUnion hdisj]
    simp only [Finset.card_map]
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hterm : ∀ x ∈ S, (H.neighborFinset x ∩ S).card +
      (H.neighborFinset x ∩ (Finset.univ \ S)).card = d := by
    intro x _
    have hdisj : Disjoint (H.neighborFinset x ∩ S) (H.neighborFinset x ∩ (Finset.univ \ S)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_inter, Finset.mem_sdiff] at hy1 hy2
      exact hy2.2.2 hy1.2
    have hunion : (H.neighborFinset x ∩ S) ∪ (H.neighborFinset x ∩ (Finset.univ \ S)) =
        H.neighborFinset x := by
      ext y
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      SimpleGraph.card_neighborFinset_eq_degree, hregH x]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

omit [Fintype V] in
lemma card_mul_pred_eq_offDiag (A : Finset V) :
    A.card * (A.card - 1) = ((A ×ˢ A).filter fun p => p.1 ≠ p.2).card := by
  let f : V → Finset (V × V) := fun x =>
    (A.erase x).map ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩
  have hset : (A ×ˢ A).filter (fun p => p.1 ≠ p.2) = A.biUnion f := by
    ext ⟨x, y⟩
    simp only [f, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_map, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      exact ⟨x, hx, y, ⟨hxy.symm, hy⟩, rfl⟩
    · rintro ⟨x', hx', y', ⟨hyx', hy'⟩, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨⟨hx', hy'⟩, hyx'.symm⟩
  have hdisj : (A : Set V).PairwiseDisjoint f := by
    intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ ha hb
    simp only [f, Finset.mem_map] at ha hb
    rcases ha with ⟨_, _, h1'⟩
    rcases hb with ⟨_, _, h2'⟩
    exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
  rw [hset, Finset.card_biUnion hdisj]
  have hterm : ∀ x ∈ A, (f x).card = A.card - 1 := by
    intro x hx
    dsimp only [f]
    rw [Finset.card_map, Finset.card_erase_of_mem hx]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

lemma sum_dS_mul_pred (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC4 : IsC4Free G) (S : Finset V) :
    ∑ v : V, dS G S v * (dS G S v - 1) =
      S.card * (S.card - 1) - twiceEHIn (missingPairGraph G) S := by
  have h1 : ∀ v : V, dS G S v * (dS G S v - 1) =
      ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2),
        if G.Adj v p.1 ∧ G.Adj v p.2 then 1 else 0 := by
    intro v
    rw [dS, card_mul_pred_eq_offDiag, Finset.card_filter]
    have hsub : ((G.neighborFinset v ∩ S) ×ˢ (G.neighborFinset v ∩ S)).filter
        (fun p => p.1 ≠ p.2) =
        ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).filter
          (fun p => G.Adj v p.1 ∧ G.Adj v p.2) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inter,
        SimpleGraph.mem_neighborFinset]
      tauto
    rw [← Finset.card_filter, hsub, Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hpair : ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2),
      (∑ v : V, if G.Adj v p.1 ∧ G.Adj v p.2 then 1 else 0) =
        if (missingPairGraph G).Adj p.1 p.2 then 0 else 1 := by
    rintro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    have hxy : x ≠ y := hp.2
    rw [← Finset.card_filter]
    have hinter : (Finset.univ.filter fun v : V => G.Adj v x ∧ G.Adj v y) =
        G.neighborFinset x ∩ G.neighborFinset y := by
      ext v
      simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
    rw [hinter]
    by_cases hH : (missingPairGraph G).Adj x y
    · simp [hH, hH.2]
    · simp only [hH, ↓reduceIte]
      have hne0 : (G.neighborFinset x ∩ G.neighborFinset y).card ≠ 0 :=
        fun h0 => hH ⟨hxy, h0⟩
      have hle := c4Free_commonNeighbors_card_le_one hC4 hxy
      omega
  rw [Finset.sum_congr rfl hpair]
  have hsplit : ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).card =
      ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ (missingPairGraph G).Adj p.1 p.2)).card +
      ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ (missingPairGraph G).Adj p.1 p.2)).card := by
    have hdisj : Disjoint
        ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ (missingPairGraph G).Adj p.1 p.2)
        ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ¬ (missingPairGraph G).Adj p.1 p.2) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      exact hp2.2.2 hp1.2.2
    have hunion :
        ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ (missingPairGraph G).Adj p.1 p.2) ∪
        ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ¬ (missingPairGraph G).Adj p.1 p.2) =
        (S ×ˢ S).filter fun p => p.1 ≠ p.2 := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hH_eq : ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ (missingPairGraph G).Adj p.1 p.2).card =
      twiceEHIn (missingPairGraph G) S := by
    unfold twiceEHIn
    congr 1
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, _, hH⟩
      exact ⟨hp, hH⟩
    · rintro ⟨hp, hH⟩
      exact ⟨hp, hH.1, hH⟩
  have hsum_eq :
      ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2),
        (if (missingPairGraph G).Adj p.1 p.2 then 0 else 1) =
      ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ¬ (missingPairGraph G).Adj p.1 p.2).card := by
    have hite : ∀ p : V × V,
        (if (missingPairGraph G).Adj p.1 p.2 then (0 : ℕ) else 1) =
        (if ¬ (missingPairGraph G).Adj p.1 p.2 then 1 else 0) := by
      intro p
      by_cases hH : (missingPairGraph G).Adj p.1 p.2 <;> simp [hH]
    simp_rw [hite]
    rw [← Finset.sum_filter (p := fun p : V × V => ¬ (missingPairGraph G).Adj p.1 p.2)
      (f := fun _ => (1 : ℕ))]
    rw [← Finset.card_eq_sum_ones]
    congr 1
    ext p
    simp only [Finset.mem_filter]
    tauto
  rw [hsum_eq]
  rw [hH_eq] at hsplit
  rw [← card_mul_pred_eq_offDiag S] at hsplit
  omega

/-- **Theorem (Master Variance–Cut Law in $\mathbb{Z}$).** -/
theorem variance_cut_int (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (hq : 1 ≤ q) (hcard : Fintype.card V = q * q)
    (hreg : G.IsRegularOfDegree q) (hC4 : IsC4Free G) (S : Finset V) :
    ∑ v : V, ((q : ℤ) * (dS G S v : ℤ) - (S.card : ℤ)) ^ 2 =
      (q : ℤ) ^ 2 * (eHCut (missingPairGraph G) S : ℤ) := by
  let H := missingPairGraph G
  have hregH : H.IsRegularOfDegree (q - 1) :=
    missingPairGraph_isRegular hq hcard hreg hC4
  have hsum1 : ∑ v : V, (dS G S v : ℤ) = (q : ℤ) * (S.card : ℤ) := by
    exact_mod_cast sum_dS_eq G hreg S
  have hmul_pred := sum_dS_mul_pred G hC4 S
  have hcut := twiceEHIn_add_eHCut H hregH S
  have htwice_le : twiceEHIn H S ≤ S.card * (S.card - 1) := by
    unfold twiceEHIn
    rw [card_mul_pred_eq_offDiag S]
    refine Finset.card_le_card fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  have hsum_sq : ∑ v : V, (dS G S v : ℤ) ^ 2 =
      (S.card : ℤ) ^ 2 + (eHCut H S : ℤ) := by
    have hnat : ∑ v : V, dS G S v * dS G S v =
        ∑ v : V, (dS G S v * (dS G S v - 1) + dS G S v) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rcases Nat.eq_zero_or_pos (dS G S v) with h0 | hpos
      · simp [h0]
      · zify [hpos]
        ring
    rw [Finset.sum_add_distrib, hmul_pred, sum_dS_eq G hreg S] at hnat
    have hnat_z : (∑ v : V, (dS G S v : ℤ) ^ 2) =
        ((S.card * (S.card - 1) - twiceEHIn H S : ℕ) : ℤ) + (q * S.card : ℤ) := by
      have : (∑ v : V, (dS G S v : ℤ) ^ 2) = ((∑ v : V, dS G S v * dS G S v : ℕ) : ℤ) := by
        push_cast
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [this, hnat]
      push_cast
      rfl
    rw [hnat_z]
    have htwice_z : ((S.card * (S.card - 1) - twiceEHIn H S : ℕ) : ℤ) =
        (S.card : ℤ) * ((S.card : ℤ) - 1) - (twiceEHIn H S : ℤ) := by
      rcases Nat.eq_zero_or_pos S.card with hs0 | hspos
      · simp only [hs0, Nat.zero_mul] at htwice_le
        have htw0 : twiceEHIn H S = 0 := by omega
        simp [hs0, htw0]
      · zify [htwice_le, hspos]
    have hcut_z : (twiceEHIn H S : ℤ) + (eHCut H S : ℤ) = ((q : ℤ) - 1) * (S.card : ℤ) := by
      have := congrArg (Nat.cast (R := ℤ)) hcut
      push_cast [hq] at this
      exact this
    rw [htwice_z]
    linarith
  have hexpand : ∀ v : V,
      ((q : ℤ) * (dS G S v : ℤ) - (S.card : ℤ)) ^ 2 =
        (q : ℤ) ^ 2 * (dS G S v : ℤ) ^ 2 -
        2 * (q : ℤ) * (S.card : ℤ) * (dS G S v : ℤ) + (S.card : ℤ) ^ 2 := by
    intro v; ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  rw [hsum_sq, hsum1]
  push_cast
  ring

/-- **Theorem (Universal Modular Isoperimetric Floor on $H$).** -/
theorem modular_cut_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (hq : 1 ≤ q) (hcard : Fintype.card V = q * q)
    (hreg : G.IsRegularOfDegree q) (hC4 : IsC4Free G) (S : Finset V) :
    (S.card % q) * (q - S.card % q) ≤ eHCut (missingPairGraph G) S := by
  let c : ℕ := S.card / q
  let r : ℕ := S.card % q
  have hdiv : S.card = q * c + r := (Nat.div_add_mod S.card q).symm
  have hsum_d : ∑ v : V, (dS G S v : ℤ) = (q : ℤ) * (S.card : ℤ) := by
    exact_mod_cast sum_dS_eq G hreg S
  have hpt : ∀ v : V,
      ((q : ℤ) * (dS G S v : ℤ) - (S.card : ℤ)) ^ 2 ≥
        (q : ℤ) * ((q : ℤ) - 2 * (r : ℤ)) * ((dS G S v : ℤ) - (c : ℤ)) + (r : ℤ) ^ 2 := by
    intro v
    let x : ℤ := (dS G S v : ℤ) - (c : ℤ)
    have hqsr : (q : ℤ) * (dS G S v : ℤ) - (S.card : ℤ) = (q : ℤ) * x - (r : ℤ) := by
      have : (S.card : ℤ) = (q : ℤ) * (c : ℤ) + (r : ℤ) := by exact_mod_cast hdiv
      dsimp [x]; linarith
    have hx_nonneg : 0 ≤ x * (x - 1) := by
      rcases le_or_gt x 0 with hx0 | hx1
      · nlinarith
      · have : 1 ≤ x := by omega
        nlinarith
    have hdiff : ((q : ℤ) * x - (r : ℤ)) ^ 2 -
        ((q : ℤ) * ((q : ℤ) - 2 * (r : ℤ)) * x + (r : ℤ) ^ 2) =
        (q : ℤ) ^ 2 * (x * (x - 1)) := by ring
    have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := sq_nonneg _
    have hmul_nn : 0 ≤ (q : ℤ) ^ 2 * (x * (x - 1)) := mul_nonneg hq2 hx_nonneg
    have hsub_ge : (q : ℤ) * ((q : ℤ) - 2 * (r : ℤ)) * x + (r : ℤ) ^ 2 ≤
        ((q : ℤ) * x - (r : ℤ)) ^ 2 := by linarith
    simpa only [← hqsr, x] using hsub_ge
  have hsum_lb := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt v
  rw [variance_cut_int G hq hcard hreg hC4 S] at hsum_lb
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at hsum_lb
  rw [hsum_d] at hsum_lb
  push_cast at hsum_lb
  have hqr_sum : (q : ℤ) * (S.card : ℤ) - (q : ℤ) * (q : ℤ) * (c : ℤ) = (q : ℤ) * (r : ℤ) := by
    have hsc : (S.card : ℤ) = (q : ℤ) * (c : ℤ) + (r : ℤ) := by exact_mod_cast hdiv
    rw [hsc]; ring
  have hineq : (q : ℤ) ^ 2 * ((r : ℤ) * ((q : ℤ) - (r : ℤ))) ≤
      (q : ℤ) ^ 2 * (eHCut (missingPairGraph G) S : ℤ) := by
    calc (q : ℤ) ^ 2 * ((r : ℤ) * ((q : ℤ) - (r : ℤ)))
        = (q : ℤ) * ((q : ℤ) - 2 * (r : ℤ)) * ((q : ℤ) * (r : ℤ)) +
            ↑(q * q) * (r : ℤ) ^ 2 := by push_cast; ring
      _ = (q : ℤ) * ((q : ℤ) - 2 * (r : ℤ)) *
            ((q : ℤ) * (S.card : ℤ) - (q : ℤ) * (q : ℤ) * (c : ℤ)) +
            ↑(q * q) * (r : ℤ) ^ 2 := by rw [hqr_sum]
      _ ≤ (q : ℤ) ^ 2 * (eHCut (missingPairGraph G) S : ℤ) := hsum_lb
  have hq2_pos : (0 : ℤ) < (q : ℤ) ^ 2 := by positivity
  have hle_z : (r : ℤ) * ((q : ℤ) - (r : ℤ)) ≤ (eHCut (missingPairGraph G) S : ℤ) :=
    le_of_mul_le_mul_left hineq hq2_pos
  have hr_le : r ≤ q := le_of_lt (Nat.mod_lt S.card hq)
  dsimp only [r] at hle_z hr_le
  zify [hr_le]
  exact hle_z

/-- **Theorem (Component Quantization).** Every connected component $C$ of $H$ has size divisible by $q$, and every vertex of $G$ has exact degree $|C|/q$ into $C$. -/
theorem component_quantization (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (hq : 1 ≤ q) (hcard : Fintype.card V = q * q)
    (hreg : G.IsRegularOfDegree q) (hC4 : IsC4Free G) {C : Finset V}
    (hclosed : ∀ u ∈ C, ∀ v : V, (missingPairGraph G).Adj u v → v ∈ C) :
    C.card % q = 0 ∧ ∀ v : V, dS G C v = C.card / q := by
  have hcut0 : eHCut (missingPairGraph G) C = 0 := by
    unfold eHCut
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨u, v⟩ hp hAdj
    simp only [Finset.mem_product, Finset.mem_sdiff] at hp
    exact hp.2.2 (hclosed u hp.1 v hAdj)
  have hmod := modular_cut_lower_bound G hq hcard hreg hC4 C
  rw [hcut0] at hmod
  have hr_lt : C.card % q < q := Nat.mod_lt C.card hq
  have hr0 : C.card % q = 0 := by
    by_contra hne
    have h1 : 1 ≤ C.card % q := Nat.pos_of_ne_zero hne
    have h2 : 1 ≤ q - C.card % q := by omega
    nlinarith
  refine ⟨hr0, fun v => ?_⟩
  have hvar := variance_cut_int G hq hcard hreg hC4 C
  rw [hcut0] at hvar
  simp only [Nat.cast_zero, mul_zero] at hvar
  have hzero : ∀ u ∈ (Finset.univ : Finset V),
      ((q : ℤ) * (dS G C u : ℤ) - (C.card : ℤ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun u _ => sq_nonneg _).1 hvar
  have hvu := sq_eq_zero_iff.1 (hzero v (Finset.mem_univ v))
  have hdiv : C.card = q * (C.card / q) := by
    have := Nat.div_add_mod C.card q
    omega
  have hdiv_z : (C.card : ℤ) = (q : ℤ) * ((C.card / q : ℕ) : ℤ) := by exact_mod_cast hdiv
  have hq_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have heq_z : (dS G C v : ℤ) = ((C.card / q : ℕ) : ℤ) := by nlinarith
  exact_mod_cast heq_z

end VarianceCut

end C4FreeVarianceCut
