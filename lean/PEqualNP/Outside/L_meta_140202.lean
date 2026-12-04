import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140202_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140202_aux

theorem PEqualNP.Outside.L_meta_140202 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14754072758166028032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140202_aux.witness, PEqualNP.Outside.L_meta_140202_aux.basis, by decide, ?_⟩
  decide +kernel
