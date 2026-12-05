import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144446_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 1]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144446_aux

theorem PEqualNP.Outside.L_meta_144446 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14758239902941302015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144446_aux.witness, PEqualNP.Outside.L_meta_144446_aux.basis, by decide, ?_⟩
  decide +kernel
