import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16418_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16418_aux

theorem PEqualNP.Outside.L_lib_16418 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4539840444390228180 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16418_aux.witness, PEqualNP.Outside.L_lib_16418_aux.basis, by decide, ?_⟩
  decide +kernel
