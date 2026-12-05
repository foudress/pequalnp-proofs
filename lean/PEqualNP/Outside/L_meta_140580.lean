import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140580_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140580_aux

theorem PEqualNP.Outside.L_meta_140580 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216910360358863040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140580_aux.witness, PEqualNP.Outside.L_meta_140580_aux.basis, by decide, ?_⟩
  decide +kernel
