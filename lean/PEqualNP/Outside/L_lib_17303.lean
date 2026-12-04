import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17303_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [12, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17303_aux

theorem PEqualNP.Outside.L_lib_17303 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6053117188007439018 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17303_aux.witness, PEqualNP.Outside.L_lib_17303_aux.basis, by decide, ?_⟩
  decide +kernel
