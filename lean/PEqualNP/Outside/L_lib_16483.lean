import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16483_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.or, [14, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16483_aux

theorem PEqualNP.Outside.L_lib_16483 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302309953995473071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16483_aux.witness, PEqualNP.Outside.L_lib_16483_aux.basis, by decide, ?_⟩
  decide +kernel
