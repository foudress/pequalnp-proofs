import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144338_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144338_aux

theorem PEqualNP.Outside.L_meta_144338 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5764607523034234880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144338_aux.witness, PEqualNP.Outside.L_meta_144338_aux.basis, by decide, ?_⟩
  decide +kernel
