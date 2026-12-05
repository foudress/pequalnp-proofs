import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144760_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [1, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144760_aux

theorem PEqualNP.Outside.L_meta_144760 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771754000361443327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144760_aux.witness, PEqualNP.Outside.L_meta_144760_aux.basis, by decide, ?_⟩
  decide +kernel
