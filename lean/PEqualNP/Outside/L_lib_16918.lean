import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16918_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [13, 0]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.or, [12, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16918_aux

theorem PEqualNP.Outside.L_lib_16918 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743094221205770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16918_aux.witness, PEqualNP.Outside.L_lib_16918_aux.basis, by decide, ?_⟩
  decide +kernel
