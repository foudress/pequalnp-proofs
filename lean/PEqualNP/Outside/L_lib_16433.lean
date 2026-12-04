import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16433_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 11]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16433_aux

theorem PEqualNP.Outside.L_lib_16433 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6848390681519123688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16433_aux.witness, PEqualNP.Outside.L_lib_16433_aux.basis, by decide, ?_⟩
  decide +kernel
