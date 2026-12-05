import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144993_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144993_aux

theorem PEqualNP.Outside.L_meta_144993 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4785439681871957 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144993_aux.witness, PEqualNP.Outside.L_meta_144993_aux.basis, by decide, ?_⟩
  decide +kernel
