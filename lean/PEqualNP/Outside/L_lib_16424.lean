import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16424_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16424_aux

theorem PEqualNP.Outside.L_lib_16424 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757416372875289122 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16424_aux.witness, PEqualNP.Outside.L_lib_16424_aux.basis, by decide, ?_⟩
  decide +kernel
