import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16749_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [13, 10]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16749_aux

theorem PEqualNP.Outside.L_lib_16749 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6181286974432280512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16749_aux.witness, PEqualNP.Outside.L_lib_16749_aux.basis, by decide, ?_⟩
  decide +kernel
