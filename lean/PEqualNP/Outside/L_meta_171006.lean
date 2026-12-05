import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171006_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171006_aux

theorem PEqualNP.Outside.L_meta_171006 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18424220212937095850 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_171006_aux.witness, PEqualNP.Outside.L_meta_171006_aux.basis, by decide, ?_⟩
  decide +kernel
