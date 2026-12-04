import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17057_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [12, 2]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [6, 15]⟩,
    ⟨.and, [16, 11]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17057_aux

theorem PEqualNP.Outside.L_lib_17057 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374874447320752372 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17057_aux.witness, PEqualNP.Outside.L_lib_17057_aux.basis, by decide, ?_⟩
  decide +kernel
