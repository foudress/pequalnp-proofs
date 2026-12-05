import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156023_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156023_aux

theorem PEqualNP.Outside.L_meta_156023 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (889058230479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_156023_aux.witness, PEqualNP.Outside.L_meta_156023_aux.basis, by decide, ?_⟩
  decide +kernel
