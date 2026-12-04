import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16958_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [12, 6]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16958_aux

theorem PEqualNP.Outside.L_lib_16958 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365810664675709339 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16958_aux.witness, PEqualNP.Outside.L_lib_16958_aux.basis, by decide, ?_⟩
  decide +kernel
