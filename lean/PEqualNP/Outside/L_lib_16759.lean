import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16759_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.and, [12, 3]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16759_aux

theorem PEqualNP.Outside.L_lib_16759 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9153649841988587018 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16759_aux.witness, PEqualNP.Outside.L_lib_16759_aux.basis, by decide, ?_⟩
  decide +kernel
