import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161350_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_161350_aux

theorem PEqualNP.Outside.L_meta_161350 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6868269808804232960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_161350_aux.witness, PEqualNP.Outside.L_meta_161350_aux.basis, by decide, ?_⟩
  decide +kernel
