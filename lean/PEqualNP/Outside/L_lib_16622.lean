import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16622_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.and, [13, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16622_aux

theorem PEqualNP.Outside.L_lib_16622 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297923224581241904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16622_aux.witness, PEqualNP.Outside.L_lib_16622_aux.basis, by decide, ?_⟩
  decide +kernel
