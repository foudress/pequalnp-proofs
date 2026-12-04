import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17042_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17042_aux

theorem PEqualNP.Outside.L_lib_17042 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18070749343606389498 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17042_aux.witness, PEqualNP.Outside.L_lib_17042_aux.basis, by decide, ?_⟩
  decide +kernel
