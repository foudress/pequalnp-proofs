import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144579_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144579_aux

theorem PEqualNP.Outside.L_meta_144579 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641477096079615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144579_aux.witness, PEqualNP.Outside.L_meta_144579_aux.basis, by decide, ?_⟩
  decide +kernel
