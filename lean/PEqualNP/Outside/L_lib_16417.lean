import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16417_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.and, [11, 1]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [0, 15]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16417_aux

theorem PEqualNP.Outside.L_lib_16417 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17490444638378656306 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16417_aux.witness, PEqualNP.Outside.L_lib_16417_aux.basis, by decide, ?_⟩
  decide +kernel
