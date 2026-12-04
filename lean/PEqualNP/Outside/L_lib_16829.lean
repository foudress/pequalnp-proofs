import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16829_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16829_aux

theorem PEqualNP.Outside.L_lib_16829 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23978582512365728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16829_aux.witness, PEqualNP.Outside.L_lib_16829_aux.basis, by decide, ?_⟩
  decide +kernel
