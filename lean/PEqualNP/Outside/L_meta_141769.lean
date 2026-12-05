import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141769_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 1]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141769_aux

theorem PEqualNP.Outside.L_meta_141769 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958926089846784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141769_aux.witness, PEqualNP.Outside.L_meta_141769_aux.basis, by decide, ?_⟩
  decide +kernel
