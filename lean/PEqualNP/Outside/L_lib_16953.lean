import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16953_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16953_aux

theorem PEqualNP.Outside.L_lib_16953 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (931136406600851616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16953_aux.witness, PEqualNP.Outside.L_lib_16953_aux.basis, by decide, ?_⟩
  decide +kernel
