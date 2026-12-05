import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152153_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152153_aux

theorem PEqualNP.Outside.L_meta_152153 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081161886794383121 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_152153_aux.witness, PEqualNP.Outside.L_meta_152153_aux.basis, by decide, ?_⟩
  decide +kernel
