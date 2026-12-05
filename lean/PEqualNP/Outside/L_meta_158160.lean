import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158160_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.or, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158160_aux

theorem PEqualNP.Outside.L_meta_158160 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446603890271961280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158160_aux.witness, PEqualNP.Outside.L_meta_158160_aux.basis, by decide, ?_⟩
  decide +kernel
