import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16654_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16654_aux

theorem PEqualNP.Outside.L_lib_16654 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17183203125738016575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16654_aux.witness, PEqualNP.Outside.L_lib_16654_aux.basis, by decide, ?_⟩
  decide +kernel
