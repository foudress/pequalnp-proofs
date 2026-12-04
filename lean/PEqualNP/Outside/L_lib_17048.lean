import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17048_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [11, 2]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17048_aux

theorem PEqualNP.Outside.L_lib_17048 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443651162717553408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17048_aux.witness, PEqualNP.Outside.L_lib_17048_aux.basis, by decide, ?_⟩
  decide +kernel
