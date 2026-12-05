import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164806_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164806_aux

theorem PEqualNP.Outside.L_meta_164806 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084990226802592458 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_164806_aux.witness, PEqualNP.Outside.L_meta_164806_aux.basis, by decide, ?_⟩
  decide +kernel
