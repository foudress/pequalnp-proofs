import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142511_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142511_aux

theorem PEqualNP.Outside.L_meta_142511 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214412031999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_142511_aux.witness, PEqualNP.Outside.L_meta_142511_aux.basis, by decide, ?_⟩
  decide +kernel
