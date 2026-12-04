import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16891_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [11, 3]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [15, 14]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16891_aux

theorem PEqualNP.Outside.L_lib_16891 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170147049148447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16891_aux.witness, PEqualNP.Outside.L_lib_16891_aux.basis, by decide, ?_⟩
  decide +kernel
