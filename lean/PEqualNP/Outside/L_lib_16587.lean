import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16587_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16587_aux

theorem PEqualNP.Outside.L_lib_16587 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608387109377489776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16587_aux.witness, PEqualNP.Outside.L_lib_16587_aux.basis, by decide, ?_⟩
  decide +kernel
