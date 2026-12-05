import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170030_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170030_aux

theorem PEqualNP.Outside.L_meta_170030 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527556027729300684 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_170030_aux.witness, PEqualNP.Outside.L_meta_170030_aux.basis, by decide, ?_⟩
  decide +kernel
