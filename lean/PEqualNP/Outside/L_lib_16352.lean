import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16352_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [13, 3]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16352_aux

theorem PEqualNP.Outside.L_lib_16352 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17800204262287314807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16352_aux.witness, PEqualNP.Outside.L_lib_16352_aux.basis, by decide, ?_⟩
  decide +kernel
