import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17044_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [12, 0]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17044_aux

theorem PEqualNP.Outside.L_lib_17044 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14846956196497236650 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17044_aux.witness, PEqualNP.Outside.L_lib_17044_aux.basis, by decide, ?_⟩
  decide +kernel
