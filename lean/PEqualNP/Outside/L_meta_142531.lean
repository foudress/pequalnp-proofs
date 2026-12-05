import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142531_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [6, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142531_aux

theorem PEqualNP.Outside.L_meta_142531 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085031140661063680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142531_aux.witness, PEqualNP.Outside.L_meta_142531_aux.basis, by decide, ?_⟩
  decide +kernel
