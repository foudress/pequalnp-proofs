import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16584_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16584_aux

theorem PEqualNP.Outside.L_lib_16584 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18270538049454997367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16584_aux.witness, PEqualNP.Outside.L_lib_16584_aux.basis, by decide, ?_⟩
  decide +kernel
