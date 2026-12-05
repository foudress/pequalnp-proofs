import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159409_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [11, 7]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159409_aux

theorem PEqualNP.Outside.L_meta_159409 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (260579960868095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159409_aux.witness, PEqualNP.Outside.L_meta_159409_aux.basis, by decide, ?_⟩
  decide +kernel
