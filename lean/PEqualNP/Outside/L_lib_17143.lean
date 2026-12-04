import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17143_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 13]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17143_aux

theorem PEqualNP.Outside.L_lib_17143 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3531158571264637450 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17143_aux.witness, PEqualNP.Outside.L_lib_17143_aux.basis, by decide, ?_⟩
  decide +kernel
