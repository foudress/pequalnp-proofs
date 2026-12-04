import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16463_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16463_aux

theorem PEqualNP.Outside.L_lib_16463 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13526842939176757933 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16463_aux.witness, PEqualNP.Outside.L_lib_16463_aux.basis, by decide, ?_⟩
  decide +kernel
