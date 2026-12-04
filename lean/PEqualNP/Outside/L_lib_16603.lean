import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16603_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.or, [12, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16603_aux

theorem PEqualNP.Outside.L_lib_16603 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10055280710783013205 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16603_aux.witness, PEqualNP.Outside.L_lib_16603_aux.basis, by decide, ?_⟩
  decide +kernel
