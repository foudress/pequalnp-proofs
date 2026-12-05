import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158705_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [9, 2]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158705_aux

theorem PEqualNP.Outside.L_meta_158705 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17348130476090519552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158705_aux.witness, PEqualNP.Outside.L_meta_158705_aux.basis, by decide, ?_⟩
  decide +kernel
