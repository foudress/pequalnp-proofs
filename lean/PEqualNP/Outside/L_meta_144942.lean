import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144942_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144942_aux

theorem PEqualNP.Outside.L_meta_144942 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463285938094240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144942_aux.witness, PEqualNP.Outside.L_meta_144942_aux.basis, by decide, ?_⟩
  decide +kernel
