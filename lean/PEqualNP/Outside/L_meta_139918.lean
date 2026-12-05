import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139918_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139918_aux

theorem PEqualNP.Outside.L_meta_139918 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18301878288525382997 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139918_aux.witness, PEqualNP.Outside.L_meta_139918_aux.basis, by decide, ?_⟩
  decide +kernel
