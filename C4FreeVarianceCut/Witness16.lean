import C4FreeVarianceCut.Independence
import Mathlib.Tactic

namespace C4FreeVarianceCut

/-- Explicit $4$-regular $C_4$-free graph $G_{16}$ on $16$ vertices ($\mathbb{Z}_8 \sqcup \mathbb{Z}_8$). -/
def g16Rel (u v : Fin 16) : Bool :=
  let i := u.val
  let j := v.val
  if i < 8 ∧ j < 8 then
    ((i + 1) % 8 == j) || ((j + 1) % 8 == i)
  else if 8 ≤ i ∧ 8 ≤ j then
    let a := i - 8
    let b := j - 8
    ((a + 3) % 8 == b) || ((b + 3) % 8 == a)
  else if i < 8 ∧ 8 ≤ j then
    let b := j - 8
    (b == i) || ((b + 1) % 8 == i)
  else
    let a := i - 8
    (a == j) || ((a + 1) % 8 == j)

def G16 : SimpleGraph (Fin 16) where
  Adj u v := g16Rel u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelG16 : DecidableRel G16.Adj :=
  fun u v => inferInstanceAs (Decidable (g16Rel u v = true))

lemma g16_neighborFinset_eq (v : Fin 16) :
    G16.neighborFinset v = Finset.univ.filter (fun w => g16Rel v w = true) := by
  ext w
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
  simp [G16]

theorem G16_regular : G16.IsRegularOfDegree 4 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, g16_neighborFinset_eq]
  revert v
  decide

theorem G16_c4free : IsC4Free G16 := by
  apply c4Free_of_commonNeighbors_card_le_one
  intro u v huv
  simp only [g16_neighborFinset_eq]
  revert u v huv
  decide

theorem G16_alpha_le_5 {I : Finset (Fin 16)}
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G16.Adj x y) : I.card ≤ 5 :=
  alpha_le_5_of_q4 G16 (by decide) G16_regular G16_c4free hI

def G16_witness_indep5 : Finset (Fin 16) := {0, 2, 4, 13, 14}

theorem G16_witness_indep5_card : G16_witness_indep5.card = 5 := by decide

theorem G16_witness_indep5_ok :
    ∀ x ∈ G16_witness_indep5, ∀ y ∈ G16_witness_indep5, ¬ G16.Adj x y := by decide

theorem G16_variance_check_S4 :
    eHCut (missingPairGraph G16) ({0, 1, 2, 3} : Finset (Fin 16)) = 10 := by
  unfold eHCut
  have hrel : ∀ p : Fin 16 × Fin 16,
      (missingPairGraph G16).Adj p.1 p.2 ↔
        (p.1 ≠ p.2 ∧
          (Finset.univ.filter (fun w : Fin 16 => g16Rel p.1 w = true) ∩
            Finset.univ.filter (fun w : Fin 16 => g16Rel p.2 w = true)).card = 0) := by
    intro ⟨u, v⟩
    simp only [missingPairGraph, g16_neighborFinset_eq]
  simp_rw [hrel]
  decide

end C4FreeVarianceCut
