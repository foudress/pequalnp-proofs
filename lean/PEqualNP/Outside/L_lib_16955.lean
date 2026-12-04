import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16955_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [15, 14]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16955_aux

theorem PEqualNP.Outside.L_lib_16955 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3327929368633663728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16955_aux.witness, PEqualNP.Outside.L_lib_16955_aux.basis, by decide, ?_⟩
  decide +kernel
