import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17074_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.and, [4, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [16, 12]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17074_aux

theorem PEqualNP.Outside.L_lib_17074 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17901808521086107750 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17074_aux.witness, PEqualNP.Outside.L_lib_17074_aux.basis, by decide, ?_⟩
  decide +kernel
