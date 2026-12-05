import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143707_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [8, 7]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143707_aux

theorem PEqualNP.Outside.L_meta_143707 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47850746040811520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143707_aux.witness, PEqualNP.Outside.L_meta_143707_aux.basis, by decide, ?_⟩
  decide +kernel
