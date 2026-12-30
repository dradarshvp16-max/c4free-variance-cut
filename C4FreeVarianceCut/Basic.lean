import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

namespace C4FreeVarianceCut

section Basic

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A simple graph is $C_4$-free if it contains no $4$-cycle. -/
def IsC4Free (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False

lemma c4Free_commonNeighbors_card_le_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hC4 : IsC4Free G) {u v : V} (huv : u ≠ v) :
    (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 := by
  refine Finset.card_le_one.2 fun x hx y hy => ?_
  by_contra hxy
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx hy
  exact hC4 u x v y huv hxy hx.1 ((G.adj_comm _ _).1 hx.2) hy.2 ((G.adj_comm _ _).1 hy.1)

lemma c4Free_of_commonNeighbors_card_le_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : ∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1) :
    IsC4Free G := by
  intro a b c d hac hbd hab hbc hcd hda
  have hle := h a c hac
  have hb : b ∈ G.neighborFinset a ∩ G.neighborFinset c := by
    simp [SimpleGraph.mem_neighborFinset, hab, (G.adj_comm _ _).1 hbc]
  have hd : d ∈ G.neighborFinset a ∩ G.neighborFinset c := by
    simp [SimpleGraph.mem_neighborFinset, (G.adj_comm _ _).1 hda, hcd]
  exact hbd (Finset.card_le_one.1 hle b hb d hd)

/-- The missing-pair graph $H$ on $V$: distinct vertices are adjacent in $H$ iff they have no common neighbor in $G$. -/
def missingPairGraph (G : SimpleGraph V) [DecidableRel G.Adj] : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.neighborFinset u ∩ G.neighborFinset v).card = 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelMissingPairGraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (missingPairGraph G).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

lemma not_missingPair_of_commonNeighbor {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v w : V} (huw : G.Adj u w) (hvw : G.Adj v w) :
    ¬ (missingPairGraph G).Adj u v := by
  intro h
  have hw : w ∈ G.neighborFinset u ∩ G.neighborFinset v := by
    simp [SimpleGraph.mem_neighborFinset, huw, hvw]
  have hpos : 0 < (G.neighborFinset u ∩ G.neighborFinset v).card := Finset.card_pos.2 ⟨w, hw⟩
  have h0 : (G.neighborFinset u ∩ G.neighborFinset v).card = 0 := h.2
  omega

lemma missingPairGraph_isRegular {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (hq : 1 ≤ q) (hcard : Fintype.card V = q * q)
    (hreg : G.IsRegularOfDegree q) (hC4 : IsC4Free G) :
    (missingPairGraph G).IsRegularOfDegree (q - 1) := by
  intro u
  let P : Finset (V × V) :=
    Finset.univ.filter fun p : V × V => G.Adj u p.1 ∧ G.Adj p.1 p.2 ∧ p.2 ≠ u
  let f : V → Finset (V × V) := fun w =>
    ((G.neighborFinset w).erase u).map
      ⟨fun v => (w, v), fun _ _ h => (Prod.mk.inj h).2⟩
  have hP_eq : P = (G.neighborFinset u).biUnion f := by
    ext ⟨w, v⟩
    simp only [P, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_map, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨huw, hwv, hvu⟩
      exact ⟨w, huw, v, ⟨hvu, hwv⟩, rfl⟩
    · rintro ⟨w', huw', v', ⟨hv'u, hw'v'⟩, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨huw', hw'v', hv'u⟩
  have hdisj : (G.neighborFinset u : Set V).PairwiseDisjoint f := by
    intro w₁ _ w₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ ha hb
    simp only [f, Finset.mem_map] at ha hb
    rcases ha with ⟨_, _, h1⟩
    rcases hb with ⟨_, _, h2⟩
    exact hne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
  have hP_card : P.card = q * (q - 1) := by
    rw [hP_eq, Finset.card_biUnion hdisj]
    have hterm : ∀ w ∈ G.neighborFinset u, (f w).card = q - 1 := by
      intro w hw
      have huw : u ∈ G.neighborFinset w := by
        rw [SimpleGraph.mem_neighborFinset] at hw ⊢
        exact (G.adj_comm _ _).1 hw
      simp only [f, Finset.card_map, Finset.card_erase_of_mem huw,
        SimpleGraph.card_neighborFinset_eq_degree, hreg w]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      SimpleGraph.card_neighborFinset_eq_degree, hreg u, smul_eq_mul]
  let Q : Finset V :=
    (Finset.univ.erase u).filter fun v => (G.neighborFinset u ∩ G.neighborFinset v).card = 1
  have hPQ : P.image Prod.snd = Q := by
    ext v
    simp only [Finset.mem_image, P, Q, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, Prod.exists]
    constructor
    · rintro ⟨w, v', ⟨huw, hwv', hv'u⟩, rfl⟩
      refine ⟨⟨hv'u, trivial⟩, ?_⟩
      have hw : w ∈ G.neighborFinset u ∩ G.neighborFinset v' := by
        simp [SimpleGraph.mem_neighborFinset, huw, (G.adj_comm _ _).1 hwv']
      have hpos : 1 ≤ (G.neighborFinset u ∩ G.neighborFinset v').card :=
        Finset.card_pos.2 ⟨w, hw⟩
      have hle := c4Free_commonNeighbors_card_le_one hC4 hv'u.symm
      omega
    · rintro ⟨⟨hvu, _⟩, hcard1⟩
      obtain ⟨w, hw⟩ := Finset.card_pos.1
        (by omega : 0 < (G.neighborFinset u ∩ G.neighborFinset v).card)
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
      exact ⟨w, v, ⟨hw.1, (G.adj_comm _ _).1 hw.2, hvu⟩, rfl⟩
  have hinj : Set.InjOn Prod.snd (P : Set (V × V)) := by
    intro ⟨w₁, v₁⟩ h1 ⟨w₂, v₂⟩ h2 hveq
    dsimp only at hveq
    subst hveq
    simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hw1 : w₁ ∈ G.neighborFinset u ∩ G.neighborFinset v₁ := by
      simp [SimpleGraph.mem_neighborFinset, h1.1, (G.adj_comm _ _).1 h1.2.1]
    have hw2 : w₂ ∈ G.neighborFinset u ∩ G.neighborFinset v₁ := by
      simp [SimpleGraph.mem_neighborFinset, h2.1, (G.adj_comm _ _).1 h2.2.1]
    have hle := c4Free_commonNeighbors_card_le_one hC4 h1.2.2.symm
    exact Prod.ext (Finset.card_le_one.1 hle w₁ hw1 w₂ hw2) rfl
  have hQ_card : Q.card = q * (q - 1) := by
    rw [← hPQ, Finset.card_image_of_injOn hinj, hP_card]
  have hpart : Q ∪ (missingPairGraph G).neighborFinset u = Finset.univ.erase u := by
    ext v
    simp only [Finset.mem_union, Q, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true, SimpleGraph.mem_neighborFinset]
    change (v ≠ u ∧ (G.neighborFinset u ∩ G.neighborFinset v).card = 1) ∨
        (u ≠ v ∧ (G.neighborFinset u ∩ G.neighborFinset v).card = 0) ↔ v ≠ u
    constructor
    · rintro (⟨hvu, _⟩ | ⟨huv, _⟩)
      · exact hvu
      · exact huv.symm
    · intro hvu
      have hle := c4Free_commonNeighbors_card_le_one hC4 hvu.symm
      by_cases h0 : (G.neighborFinset u ∩ G.neighborFinset v).card = 0
      · exact Or.inr ⟨hvu.symm, h0⟩
      · exact Or.inl ⟨hvu, by omega⟩
  have hdisjQH : Disjoint Q ((missingPairGraph G).neighborFinset u) := by
    rw [Finset.disjoint_left]
    intro v hvQ hvH
    simp only [Q, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hvQ hvH
    have h0 : (G.neighborFinset u ∩ G.neighborFinset v).card = 0 := hvH.2
    omega
  have hsum := Finset.card_union_of_disjoint hdisjQH
  rw [hpart, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard, hQ_card] at hsum
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases q with _ | q'
  · omega
  · have hmul : (q' + 1) * (q' + 1) = ((q' + 1) * q' + q') + 1 := by ring
    rw [hmul, Nat.add_sub_cancel, Nat.add_sub_cancel] at hsum
    simp only [Nat.add_sub_cancel]
    omega

end Basic

end C4FreeVarianceCut
