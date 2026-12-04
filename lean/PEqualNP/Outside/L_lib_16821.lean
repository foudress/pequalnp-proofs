import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16821_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [2, 14]⟩,
    ⟨.or, [15, 12]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16821_aux

theorem PEqualNP.Outside.L_lib_16821 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (22575118254399712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16821_aux.witness, PEqualNP.Outside.L_lib_16821_aux.basis, by decide, ?_⟩
  decide +kernel
