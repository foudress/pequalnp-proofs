import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144218_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144218_aux

theorem PEqualNP.Outside.L_meta_144218 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4233184192432655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144218_aux.witness, PEqualNP.Outside.L_meta_144218_aux.basis, by decide, ?_⟩
  decide +kernel
